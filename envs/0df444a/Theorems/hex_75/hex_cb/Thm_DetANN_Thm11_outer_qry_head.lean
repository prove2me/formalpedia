-- Prove2me | Theorems.hex_75.hex_cb.Thm_DetANN_Thm11_outer_qry_head
-- name    : DetANN.Thm11.outer_qry_head
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T14:46:17.59867+00:00
-- url     : https://prove2.me/theorems/75cbe768-3319-5e8e-8144-618802cdf34c
-- title:
--   Theorem 1.1, outer query: the head (pc 0 to 202)
-- statement:
--   Let $Q$ be any program that contains $\mathrm{outerQryMain}(c_0,C_b,K,C_p,X_3)$ (definition `DetANN_Thm11_OuterProg`) at offset $0$ (`Embeds`). Let $s$ be a state whose integer cells hold $n\ge2$ (cell $0$), $d$ (cell $3$), $2^k\ge d$ (cell $4$), $L\ge1$ (cell $5$) and the centre $b_T$ of the window $W_T$ (cell $9$), and whose cells $6$–$8$, $10$–$14$ hold arbitrary values $i_6,\dots,i_{14}$. Let the window $W_T$ of radius $R_T\ge0$ with $b_T-R_T\ge15$ hold $L$ and $2^k$ in integer cells $b_T,b_T+1$, the signs $\xi_\ell(r)$ in the real cells $b_T-2^k-1-(\ell2^k+r)$, and zeros in the padding query cells $b_T-1-r$, $d\le r<2^k$. Let $X\ge1$ bound the literals of the evaluation program `ev` and the integer cells of $W_T$, with $X\,2^{\mathrm{TE}(L,k)}\le R_T$.
--
--   Then for every query $q\in\mathbb R^d$, the program started on the query layout $\mathrm{queryState}(d,s,q)$ reaches pc $202$ (the window loop) after some $u\le8d+2\,\mathrm{TE}(L,k)+35$ steps with work $u$ and without halting. At that point:
--   - the cells $b_T+jL+\ell$ hold the signed block values $(A_j\bar q)_\ell$ (`signedBlocks` of the Sylvester matrix, $\bar q$ the zero-padded query);
--   - the pointers $0,1,4,5,8,15,23,37,40,46,51,58,59,63,300$ hold $0,1,d,2^k,i_7,i_{14},0,i_{12},i_{13},b_T,L,i_{11},i_{10},1,0$, and register $1$ holds $0$;
--   - every real and integer cell farther than $R_T$ from $b_T$ is unchanged.
-- source:
--   Original, written for the mission 'Deterministic Approximate Nearest Neighbors in High Dimensions' for the machine part of DetANN.theorem_1_1 (Feng, Indyk, STOC 2027 submission, Theorem 1.1, p.2; the construction of §7.4, p.19). The machine is PNormReg (definition PNormReg_Machine) with the conventions of DetANN_DataStructure.

import Mathlib
import Definitions.hex_e8.hex_39.Def_DetANN_Thm11_PreAux
import Definitions.hex_91.hex_af.Def_DetANN_Thm11_OuterProg
import Definitions.hex_e9.hex_ff.Def_DetANN_HPIMBSP
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_35.hex_c6.Def_PNormRegLib_Exec
import Definitions.hex_6d.hex_cd.Def_DetANN_DataStructure
import Definitions.hex_d9.hex_07.Def_DetANN_HPIMLayout
import Definitions.hex_85.hex_85.Def_DetANN_HPIMWF
import Definitions.hex_fe.hex_c4.Def_PNormRegLib_Reloc
import Definitions.hex_5f.hex_5d.Def_DetANN_HPIMPreBlocks
import Definitions.hex_40.hex_f6.Def_DetANN_HPIMBalProg
import Definitions.hex_03.hex_8d.Def_DetANN_Supplement_EvProg
import Definitions.hex_8c.hex_1e.Def_DetANN_Supplement_PreProg
import Definitions.hex_82.hex_18.Def_DetANN_SignChoice
import Definitions.hex_e5.hex_63.Def_DetANN_Supplement_PreDedup
import Definitions.hex_b4.hex_07.Def_DetANN_Supplement_BlockConstruction
import Definitions.hex_23.hex_23.Def_DetANN_BalancedBlocks
import Definitions.hex_1e.hex_05.Def_PNormRegLib_AddressBound
import Definitions.hex_0a.hex_d9.Def_PNormRegLib_Simulation
import Definitions.hex_7b.hex_b3.Def_DetANN_Sylvester
import Definitions.hex_6a.hex_42.Def_DetANN_SignedBlocks
import Definitions.hex_f3.hex_35.Def_DetANN_Construction
import Definitions.hex_1d.hex_6f.Def_DetANN_Thm11_Stored
import Definitions.hex_ec.hex_3d.Def_DetANN_Thm11_Split
import Definitions.hex_99.hex_b0.Def_DetANN_MGG
import Definitions.hex_71.hex_73.Def_DetANN_Multigraph
import Definitions.hex_b1.hex_94.Def_DetANN_Supplement_Greedy

namespace DetANN.HPIM
end DetANN.HPIM
namespace DetANN.HPIM.SegStep
end DetANN.HPIM.SegStep
namespace DetANN.HPIM.PP
end DetANN.HPIM.PP
namespace DetANN.HPIM.QP
end DetANN.HPIM.QP
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP DetANN.HPIM.QP
  DetANN.Supplement.Thm32

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerQryMain c0 Cb K Cp X3) 0)
include hE

/-- **The outer query, head (pc 0 → 202).** Started on the query layout of `q` over a state `s` whose
integer cells 0–14 hold the outer parameters and whose window `W_T` (centre `bT`, radius `RT`) holds
`L`, `2^k`, the signs `ξ` and zero query padding, the query program reads the parameters, copies `q`
into the cells `bT − 1 − c`, runs the relocated `ev` there, and reaches the window loop (pc 202) after
`u ≤ 8d + 2·TE L k + 35` steps, with the signed blocks `𝒜_j (pad q)` at `bT + jL + l`, the listed pointers
set, and nothing outside `W_T` changed. -/
theorem outer_qry_head (k L : ℕ) (hL : 1 ≤ L) (ξ : Fin L → Fin (2 ^ k) → Bool) (d n : ℕ) (hn : 2 ≤ n)
    (hd : d ≤ 2 ^ k) (s : State) (q : EuclideanSpace ℝ (Fin d)) (bT RT X i6 i7 i8 i10 i11 i12 i13 i14 : ℤ)
    (h15 : 15 ≤ bT - RT) (hRT : 0 ≤ RT)
    (f0 : s.integerMemory 0 = n) (f3 : s.integerMemory 3 = d) (f4 : s.integerMemory 4 = ((2 ^ k : ℕ) : ℤ))
    (f5 : s.integerMemory 5 = L) (f6 : s.integerMemory 6 = i6) (f7 : s.integerMemory 7 = i7)
    (f8 : s.integerMemory 8 = i8) (f9 : s.integerMemory 9 = bT) (f10 : s.integerMemory 10 = i10)
    (f11 : s.integerMemory 11 = i11) (f12 : s.integerMemory 12 = i12) (f13 : s.integerMemory 13 = i13)
    (f14 : s.integerMemory 14 = i14)
    (hL0 : s.integerMemory bT = L) (hd2 : s.integerMemory (bT + 1) = ((2 ^ k : ℕ) : ℤ))
    (hsg : ∀ (ℓ : Fin L) (r : Fin (2 ^ k)),
      s.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r))) = signOf (ξ ℓ r))
    (hz0 : ∀ r : ℕ, d ≤ r → r < 2 ^ k → s.core.mem (bT + (-1 - (r : ℤ))) = 0)
    (hlitX : LitBound (ev 0) X) (hX1 : 1 ≤ X) (hbI : ∀ z, |z| ≤ RT → |s.integerMemory (bT + z)| ≤ X)
    (hR : X * 2 ^ TE L k ≤ RT) :
    ∃ u, u ≤ 8 * d + 2 * TE L k + 35 ∧ (run Q (queryState d s q) detTape u).core.pc = 202 ∧
      (run Q (queryState d s q) detTape u).halted = false ∧ (run Q (queryState d s q) detTape u).work = u ∧
      (run Q (queryState d s q) detTape u).core.ptrs 0 = 0 ∧ (run Q (queryState d s q) detTape u).core.ptrs 1 = 1 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 4 = d ∧
      (run Q (queryState d s q) detTape u).core.ptrs 5 = ((2 ^ k : ℕ) : ℤ) ∧
      (run Q (queryState d s q) detTape u).core.ptrs 8 = i7 ∧ (run Q (queryState d s q) detTape u).core.ptrs 15 = i14 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 23 = 0 ∧ (run Q (queryState d s q) detTape u).core.ptrs 37 = i12 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 40 = i13 ∧ (run Q (queryState d s q) detTape u).core.ptrs 46 = bT ∧
      (run Q (queryState d s q) detTape u).core.ptrs 51 = L ∧ (run Q (queryState d s q) detTape u).core.ptrs 58 = i11 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 59 = i10 ∧ (run Q (queryState d s q) detTape u).core.ptrs 63 = 1 ∧
      (run Q (queryState d s q) detTape u).core.ptrs 300 = 0 ∧ (run Q (queryState d s q) detTape u).core.regs 1 = 0 ∧
      (∀ (j : Fin (2 ^ k)) (l : Fin L), (run Q (queryState d s q) detTape u).core.mem (bT + ((j : ℤ) * L + l)) =
        signedBlocks (sylvester k) L ξ j (padVec (2 ^ k) q) l) ∧
      (∀ z, RT < |z - bT| → (run Q (queryState d s q) detTape u).core.mem z = (queryState d s q).core.mem z ∧
        (run Q (queryState d s q) detTape u).integerMemory z = s.integerMemory z) := by
  sorry

end DetANN.Thm11
