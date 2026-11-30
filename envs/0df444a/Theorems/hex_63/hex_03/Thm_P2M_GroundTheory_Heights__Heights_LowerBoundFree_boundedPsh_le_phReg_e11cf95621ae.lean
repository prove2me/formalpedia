-- Prove2me | Theorems.hex_63.hex_03.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_phReg_e11cf95621ae
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_phReg_e11cf95621ae
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:40:20.587868+00:00
-- url     : https://prove2.me/theorems/63039bde-d959-4f6c-a224-b79323a84485
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh le ph Reg e11cf95621ae: P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh le ph Reg e11cf95621ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh le ph Reg e11cf95621ae construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh le ph Reg e11cf95621ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L39-L50

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {X : Type} [TopologicalSpace X] {D : ℕ} {A : FinHolAtlas D X} (B : BoundedPshData A)
  (ρ : Mollifier D)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_phReg_e11cf95621ae {δ t : ℝ}
    (hδ : ∀ j, cthickening δ ((B.chart j) '' closure (B.mid j)) ⊆ (B.chart j).target)
    (ht : 0 < t) (htδ : t ≤ δ) (j : Fin B.N) {x : X} (hx : x ∈ B.mid j) :
    B.ph x ≤ B.phReg ρ t j x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«boundedPsh_le_phReg» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_le_phReg_e11cf95621ae
