-- Prove2me | Theorems.hex_81.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chart_le_locSub_f3af2c095695
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chart_le_locSub_f3af2c095695
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:38:20.932132+00:00
-- url     : https://prove2.me/theorems/81777f1a-5192-449b-999e-2281f9e020e8
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart le loc Sub f3af2c095695: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart le loc Sub f3af2c0956
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart le loc Sub f3af2c095695 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart chart le loc Sub f3af2c095695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L229-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L229-L241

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chart_le_locSub_f3af2c095695 (y : (Σ k, ι k) → Ω) (m : Ideal (curveRing y)) (hm : m.IsPrime) (c : ∀ k, ι k)
    (h : ∀ p : Σ k, ι k, y p / y ⟨p.1, c p.1⟩ ∈ locSub y m hm) {r : Ω} (hr : r ∈ chartRingZ y c) :
    r ∈ locSub y m hm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointChart».«chart_le_locSub» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chart_le_locSub_f3af2c095695
