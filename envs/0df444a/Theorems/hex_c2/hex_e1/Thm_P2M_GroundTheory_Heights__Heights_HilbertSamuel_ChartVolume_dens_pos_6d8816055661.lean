-- Prove2me | Theorems.hex_c2.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_dens_pos_6d8816055661
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_dens_pos_6d8816055661
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:57.621789+00:00
-- url     : https://prove2.me/theorems/c2e11297-be07-5f5e-b24c-95c28b6bc0ab
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume dens pos 6d8816055661: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume dens pos 6d8816055661
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume dens pos 6d8816055661 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Volume dens pos 6d8816055661 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L164-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmoothChartVolume.lean#L164-L173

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_dens_pos_6d8816055661 (A : FinHolAtlas e X) (ψ : ChartPartition A) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) : 0 < dens A ψ j y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartVolume».«dens_pos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_dens_pos_6d8816055661
