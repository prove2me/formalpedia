-- Prove2me | Theorems.hex_8b.hex_bf.Thm_GlobalTheory_leadingBlock_inv_mulVec_norm_le
-- name    : GlobalTheory.leadingBlock_inv_mulVec_norm_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:20.67732+00:00
-- url     : https://prove2.me/theorems/8bbf5c55-1e48-4723-86e3-b4bed25a25d0
-- title:
--   Global Theory: leading Block inv mul Vec norm le
-- statement:
--   The Global Theory construction uses the leading Block inv mul Vec norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveDefiniteLeadingMinorInverseBound.lean#L10-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveDefiniteLeadingMinorInverseBound.lean#L10-L67

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_1d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.leadingBlock_inv_mulVec_norm_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k : Fin (m + 1)) (c : ℝ)
    (hc : 0 < c)
    (hdet : IsUnit (M.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
      (Fin.castLE (Nat.le_of_lt_succ k.isLt))).det)
    (hcoer : ∀ v : Fin m → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ M *ᵥ v).re)
    (z : Fin k → ℂ) :
    ‖(M.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
      (Fin.castLE (Nat.le_of_lt_succ k.isLt)))⁻¹ *ᵥ z‖ ≤ m / c * ‖z‖ := by sorry
