-- Prove2me | Theorems.hex_b7.hex_93.Thm_GlobalTheory_T_finite_free_spreads_out_from_localization
-- name    : GlobalTheory.T.finite_free_spreads_out_from_localization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:54:46.859304+00:00
-- url     : https://prove2.me/theorems/b793ca85-daf1-49fa-9254-3aa6fe5f80cd
-- title:
--   T: finite free spreads out from localization
-- statement:
--   The T construction uses the finite free spreads out from localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeSpreadsOutFromLocalizationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFreeSpreadsOutFromLocalizationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeSpreadsOutFromLocalization
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeSpreadsOutFromLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_free_spreads_out_from_localization : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (B : Type) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B], Module.Finite (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[R] B) → Module.Free (Localization.AtPrime q.asIdeal) ((Localization.AtPrime q.asIdeal) ⊗[R] B) → ∃ r : R, r ∉ q.asIdeal ∧ Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] B) ∧ Module.Free (Localization.Away r) (Localization.Away r ⊗[R] B) := by sorry
