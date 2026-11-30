-- Prove2me | Theorems.hex_c5.hex_d8.Thm_DetANN_Thm11_outer_pre_phase_c
-- name    : DetANN.Thm11.outer_pre_phase_c
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T10:08:38.301051+00:00
-- url     : https://prove2.me/theorems/c5d8c735-613a-4587-957a-cb32ebd40746
-- title:
--   Theorem 1.1, outer preprocessing: phase C (superblock projections into the inner windows)
-- statement:
--   Let $Q$ be any program that contains $\mathrm{outerPreMain}(c_0,C_b,K,C_p,X_3)$ (definition `DetANN_Thm11_OuterProg`) at offset $0$ (`Embeds`). From pc $1373$ in the state left by phase B (with the stated table, sign, bound and separation hypotheses), the program reaches pc $1578$ within $n\,\mathrm{Bpt}+1$ steps. For every point $i<n$, window $v<2^k$, walk $w<16^\ell$ and $l<L$, the cell $b_0+vS+1+iM+wL+l$ holds the signed block value $(A_{J(v,w)}\bar x_i)_l$ (`sbN`, `padZ`). Outside $W_T$ and these data cells nothing changed, and the integer cells of $W_T$ grow by at most the factor $2^{n\,\mathrm{TE}}$.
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
namespace DetANN.Supplement.Thm32
end DetANN.Supplement.Thm32
namespace DetANN.Thm11

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.Supplement.Thm32

variable (Q : Program) (c0 Cb K Cp X3 : ℕ) (hE : Embeds Q (outerPreMain c0 Cb K Cp X3) 0)

include hE

/-- **Phase C.** -/
lemma outer_pre_phase_c (n d k L W16 M : ℕ) (hL : 1 ≤ L) (hM : M = W16 * L)
    (ξ : Fin L → Fin (2 ^ k) → Bool) (J : ℕ → ℕ → ℕ) (hJ : ∀ v < 2 ^ k, ∀ w < W16, J v w < 2 ^ k)
    (nR nQ : ℕ) (hU : UsesBelow (ev 0) nR nQ) (x : ℕ → ℕ → ℝ)
    (rbB wB wLB bT RT b0 S Y0 : ℤ) (s : State) (hpc : s.core.pc = 1373) (hh : s.halted = false)
    (h0 : s.core.ptrs 0 = 0) (h1 : s.core.ptrs 1 = 1) (h2 : s.core.ptrs 2 = 2) (h3 : s.core.ptrs 3 = n)
    (h4 : s.core.ptrs 4 = d) (h5 : s.core.ptrs 5 = ((2 ^ k : ℕ) : ℤ)) (h8 : s.core.ptrs 8 = W16)
    (h9 : s.core.ptrs 9 = 0) (h15 : s.core.ptrs 15 = rbB) (h36 : s.core.ptrs 36 = wB)
    (h40 : s.core.ptrs 40 = wLB) (h46 : s.core.ptrs 46 = bT) (h51 : s.core.ptrs 51 = L)
    (h52 : s.core.ptrs 52 = M) (h57 : s.core.ptrs 57 = b0) (h58 : s.core.ptrs 58 = S) (h60 : s.core.ptrs 60 = 1)
    (hrb : ∀ i : ℕ, i < n → s.integerMemory (rbB + i) = 1 + (i : ℤ) * d)
    (hW : ∀ v < 2 ^ k, ∀ w < W16, s.integerMemory (wB + ((v * W16 + w : ℕ) : ℤ)) = J v w)
    (hLT : ∀ j : ℕ, j < 2 ^ k → s.integerMemory (wLB + (j : ℤ)) = (j : ℤ) * L)
    (hIL : s.integerMemory bT = L) (hId : s.integerMemory (bT + 1) = 2 ^ k)
    (hx : ∀ i : ℕ, i < n → ∀ c < d, s.core.mem (1 + (i : ℤ) * d + c) = x i c)
    (hsg : ∀ (ℓ : Fin L) (r' : Fin (2 ^ k)),
      s.core.mem (bT + (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r'))) = signOf (ξ ℓ r'))
    (hY2 : 2 ≤ Y0) (hbP : ∀ q < nQ, |s.core.ptrs (200 + q)| ≤ Y0)
    (hbI : ∀ z, |z| ≤ RT → |s.integerMemory (bT + z)| ≤ Y0) (hR : Y0 * 2 ^ (n * TE L k) ≤ RT)
    (hg1 : 1 + ((n * d : ℕ) : ℤ) ≤ bT - RT) (hg3 : bT + RT < b0) (hg4 : 1 + ((n * M : ℕ) : ℤ) ≤ S)
    (hg5 : wB + ((2 ^ k * W16 : ℕ) : ℤ) ≤ bT - RT) (hg6 : wLB + ((2 ^ k : ℕ) : ℤ) ≤ bT - RT)
    (hg7 : rbB + (n : ℤ) ≤ bT - RT) :
    ∃ u, u ≤ n * Bpt k L W16 + 1 ∧ (run Q s detTape u).core.pc = 1578 ∧ (run Q s detTape u).halted = false ∧
      (run Q s detTape u).work = s.work + u ∧
      (∀ y, y < 200 → y ∉ CP → (run Q s detTape u).core.ptrs y = s.core.ptrs y) ∧
      (∀ y, y < 200 → y ≠ 12 → (run Q s detTape u).core.regs y = s.core.regs y) ∧
      (∀ i : ℕ, i < n → ∀ v : ℕ, v < 2 ^ k → ∀ w : ℕ, w < W16 → ∀ l : ℕ, l < L →
        (run Q s detTape u).core.mem (b0 + (v : ℤ) * S + (1 + (i : ℤ) * M) + ((w * L + l : ℕ) : ℤ)) =
          sbN k L ξ (padZ k d (x i)) (J v w) l) ∧
      (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → ¬ SvAll b0 S M (2 ^ k) n z →
        (run Q s detTape u).core.mem z = s.core.mem z) ∧
      (∀ z, ¬ (bT - RT ≤ z ∧ z ≤ bT + RT) → (run Q s detTape u).integerMemory z = s.integerMemory z) ∧
      (∀ y, -RT ≤ y → y < -((2 ^ k : ℕ) : ℤ) → (run Q s detTape u).core.mem (bT + y) = s.core.mem (bT + y)) ∧
      (∀ c : ℕ, d ≤ c → c < 2 ^ k → 0 < n → (run Q s detTape u).core.mem (bT + (-1 - (c : ℤ))) = 0) ∧
      (run Q s detTape u).integerMemory bT = L ∧ (run Q s detTape u).integerMemory (bT + 1) = 2 ^ k ∧
      (∀ q < nQ, |(run Q s detTape u).core.ptrs (200 + q)| ≤ Y0 * 2 ^ (n * TE L k)) ∧
      (∀ z, |z| ≤ RT → |(run Q s detTape u).integerMemory (bT + z)| ≤ Y0 * 2 ^ (n * TE L k)) := by sorry

end DetANN.Thm11
