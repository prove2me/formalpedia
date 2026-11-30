-- Prove2me | Theorems.hex_74.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_measurableSet_chart_preimage_765a42a85997
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_measurableSet_chart_preimage_765a42a85997
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:59.110977+00:00
-- url     : https://prove2.me/theorems/745a3284-1c16-5530-b854-8f5cbb3aa31b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume measurable Set chart preimage 765a42a85997: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume measurable Set chart preimag
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume measurable Set chart preimage 765a42a85997 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume measurable Set chart preimage 765a42a85997 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L177-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L177-L188

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_measurableSet_chart_preimage_765a42a85997 (A : FinHolAtlas e X) (j : Fin A.n) {S : Set X}
    (hS : MeasurableSet S) : MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartVolume».«measurableSet_chart_preimage» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_measurableSet_chart_preimage_765a42a85997
