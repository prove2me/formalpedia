-- Prove2me | Theorems.hex_76.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_dens_a13be0d7efd2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_dens_a13be0d7efd2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:50.643141+00:00
-- url     : https://prove2.me/theorems/764a6da6-f515-4201-8e34-d8a0e17bd86a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume cont Diff On dens a13be0d7efd2: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume cont Diff On dens a13be0d7efd2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume cont Diff On dens a13be0d7efd2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume cont Diff On dens a13be0d7efd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L158-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L158-L162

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_dens_a13be0d7efd2 (A : FinHolAtlas e X) (ψ : ChartPartition A) (j : Fin A.n) :
    ContDiffOn ℝ ∞ (dens A ψ j) (A.chart j).target := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartVolume».«contDiffOn_dens» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_dens_a13be0d7efd2
