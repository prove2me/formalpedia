-- Prove2me | Theorems.hex_6c.hex_0e.Thm_DetANN_Supplement_Thm32_ev_signed_frame
-- name    : DetANN.Supplement.Thm32.ev_signed_frame
-- status  : Proved
-- author  : @milia
-- created : 2026-11-28T10:08:06.310391+00:00
-- url     : https://prove2.me/theorems/6c0e7037-c807-5a69-8c5a-b7fb509454a5
-- title:
--   Theorem 3.2 evaluation program, with frames
-- statement:
--   For any program $Q$ containing $\mathrm{ev}(\mathit{off})$ at offset $\mathit{off}$, started at pc $\mathit{off}$ with $L\ge1$ and $2^k$ in integer cells $0,1$, signs $\xi$ and a vector $z\in\mathbb R^{2^k}$ in the negative cells (the `ev_block` layout), the program halts within $82L2^k(1+k)$ steps with the signed block values $(A_jz)_\ell$ at cells $jL+\ell$, and leaves the negative real cells and the integer cells $0,1$ unchanged.
--
--   This is `ev_block` with the two frame clauses needed to run `ev` repeatedly inside the window $W_T$.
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
namespace DetANN.Supplement.Thm32

open PNormReg PNormRegLib DetANN DetANN.HPIM DetANN.HPIM.SegStep DetANN.HPIM.PP

theorem ev_signed_frame (Q : Program) (off : ℕ) (hE : Embeds Q (ev off) off) (k L : ℕ) (hL : 1 ≤ L)
    (ξ : Fin L → Fin (2 ^ k) → Bool) (z : EuclideanSpace ℝ (Fin (2 ^ k))) (s : State)
    (hpc : s.core.pc = off) (hh : s.halted = false) (h0 : s.core.ptrs 0 = 0)
    (hLm : s.integerMemory 0 = L) (hd : s.integerMemory 1 = 2 ^ k)
    (hsg : ∀ (ℓ : Fin L) (r : Fin (2 ^ k)),
      s.core.mem (-(2 ^ k : ℤ) - 1 - ((ℓ : ℤ) * 2 ^ k + r)) = signOf (ξ ℓ r))
    (hz : ∀ r : Fin (2 ^ k), s.core.mem (-1 - (r : ℤ)) = z r) :
    ∃ t, t ≤ 82 * (L * 2 ^ k * (1 + k)) ∧ (run Q s detTape t).halted = true ∧
      (run Q s detTape t).work = s.work + t ∧
      (∀ (j : Fin (2 ^ k)) (ℓ : Fin L),
        (run Q s detTape t).core.mem ((j : ℤ) * L + ℓ) = signedBlocks (sylvester k) L ξ j z ℓ) ∧
      (∀ y, y < 0 → (run Q s detTape t).core.mem y = s.core.mem y) ∧
      (∀ y, y < 2 → (run Q s detTape t).integerMemory y = s.integerMemory y) := by sorry

end DetANN.Supplement.Thm32
