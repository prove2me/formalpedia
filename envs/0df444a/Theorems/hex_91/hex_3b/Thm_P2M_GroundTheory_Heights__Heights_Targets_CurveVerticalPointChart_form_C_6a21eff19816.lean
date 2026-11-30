-- Prove2me | Theorems.hex_91.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_C_6a21eff19816
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_C_6a21eff19816
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:12.708343+00:00
-- url     : https://prove2.me/theorems/913be109-a11c-505b-85db-5b3ce8795574
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form C 6a21eff19816: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form C 6a21eff19816
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form C 6a21eff19816 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form C 6a21eff19816 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L41-L47

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_C_6a21eff19816 (n : ℤ) : IsMultiHomog (C n : MRing ι) 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointChart».«form_C» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_C_6a21eff19816
