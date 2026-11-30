-- Prove2me | Theorems.hex_67.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_FF_places_form_curve
-- name    : GlobalTheory.CompanionTheory.Ar.FF.places_form_curve
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:45:54.838179+00:00
-- url     : https://prove2.me/theorems/67f5b842-bc53-559a-8312-f054cbfa1938
-- title:
--   FF: places form curve
-- statement:
--   The FF construction uses the places form curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FunctionFieldCurveExists.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FunctionFieldCurveExists.lean#L9-L10

import Mathlib
import Definitions.hex_23.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_InhConj
import Definitions.hex_e4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FunctionFieldCurveExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FF

theorem GlobalTheory.CompanionTheory.Ar.FF.places_form_curve : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [GroundTheory.FunctionField.IsFunctionField k K], ∃ C : ACurve K, IsFFCurve k C ∧ Nonempty C.I ∧ ∀ i (x : K), IsAlgebraic k x → C.v i x ≤ 1 := by sorry
