-- Prove2me | Theorems.hex_ae.hex_51.Thm_GlobalTheory_T_finite_free_of_positiveDefinite_form_bounded_rank
-- name    : GlobalTheory.T.finite_free_of_positiveDefinite_form_bounded_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:51:39.365945+00:00
-- url     : https://prove2.me/theorems/ae51f6a6-2bfa-5db4-bb7c-2b4387bb6b95
-- title:
--   T: finite free of positive Definite form bounded rank
-- statement:
--   The T construction uses the finite free of positive Definite form bounded rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeOfPositiveDefiniteFormBoundedRankStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeOfPositiveDefiniteFormBoundedRankStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeOfPositiveDefiniteFormBoundedRank
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_f1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeOfPositiveDefiniteFormBoundedRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_free_of_positiveDefinite_form_bounded_rank : ∀ (H : Type) [AddCommGroup H] (Q : H → ℤ), (∀ f g, Q (f + g) + Q (f - g) = 2 * Q f + 2 * Q g) → (∀ f, 0 ≤ Q f) → (∀ f, Q f = 0 → f = 0) → ∀ r : ℕ, (∀ (n : ℕ) (u : Fin n → H), LinearIndependent ℤ u → n ≤ r) → Module.Finite ℤ H ∧ Module.Free ℤ H ∧ Module.finrank ℤ H ≤ r := by sorry
