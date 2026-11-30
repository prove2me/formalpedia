-- Prove2me | Theorems.hex_cf.hex_73.Thm_GlobalTheory_T_positive_definite_leading_minor_inverse_bound
-- name    : GlobalTheory.T.positive_definite_leading_minor_inverse_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:37.539044+00:00
-- url     : https://prove2.me/theorems/cf73f1d0-e04e-5083-977c-ad1c446b4ac4
-- title:
--   T: positive definite leading minor inverse bound
-- statement:
--   The T construction uses the positive definite leading minor inverse bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveDefiniteLeadingMinorInverseBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositiveDefiniteLeadingMinorInverseBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_1d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBound
import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_05.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBoundStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.positive_definite_leading_minor_inverse_bound : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (k : Fin (m + 1)) (c : ℝ), 0 < c → IsUnit (M.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt))).det → (∀ v : Fin m → ℂ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ M *ᵥ v).re) → ∀ z : Fin k → ℂ, ‖(M.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt)))⁻¹ *ᵥ z‖ ≤ m / c * ‖z‖ := by sorry
