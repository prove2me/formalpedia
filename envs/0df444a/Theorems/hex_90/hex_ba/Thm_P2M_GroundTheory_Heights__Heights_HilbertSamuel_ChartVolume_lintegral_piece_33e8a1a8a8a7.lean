-- Prove2me | Theorems.hex_90.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_lintegral_piece_33e8a1a8a8a7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_lintegral_piece_33e8a1a8a8a7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:36.760533+00:00
-- url     : https://prove2.me/theorems/90bade78-54d3-5972-bebd-26c3db5d723b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume lintegral piece 33e8a1a8a8a7: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume lintegral piece 33e8a1a8a8a7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume lintegral piece 33e8a1a8a8a7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume lintegral piece 33e8a1a8a8a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L190-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L190-L234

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_lintegral_piece_33e8a1a8a8a7 (A : FinHolAtlas e X) (ψ : ChartPartition A) (j i : Fin A.n) {S : Set X}
    (hS : MeasurableSet S) (hSj : S ⊆ (A.chart j).source) :
    ∫⁻ z in (A.chart i).target ∩ (A.chart i).symm ⁻¹' S, ENNReal.ofReal (ψ.χ i ((A.chart i).symm z)) =
      ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' S, ENNReal.ofReal (pieceDens A ψ j i y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartVolume».«lintegral_piece» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_lintegral_piece_33e8a1a8a8a7
