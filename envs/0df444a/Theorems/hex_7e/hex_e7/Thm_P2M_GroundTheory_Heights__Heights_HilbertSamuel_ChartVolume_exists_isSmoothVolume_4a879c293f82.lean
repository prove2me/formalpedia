-- Prove2me | Theorems.hex_7e.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_exists_isSmoothVolume_4a879c293f82
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_exists_isSmoothVolume_4a879c293f82
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:18:34.026151+00:00
-- url     : https://prove2.me/theorems/7ee727cd-d7b9-574c-bf69-f247a03e5695
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume exists is Smooth Volume 4a879c293f82: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume exists is Smooth Volume 4a879c293f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume exists is Smooth Volume 4a879c293f82 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume exists is Smooth Volume 4a879c293f82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L307-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L307-L327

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_exists_isSmoothVolume_4a879c293f82 [CompactSpace X] [T2Space X] [Nonempty X] (A : FinHolAtlas e X) :
    ∃ dV : Measure X, IsSmoothVolume A dV := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartVolume».«exists_isSmoothVolume» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_exists_isSmoothVolume_4a879c293f82
