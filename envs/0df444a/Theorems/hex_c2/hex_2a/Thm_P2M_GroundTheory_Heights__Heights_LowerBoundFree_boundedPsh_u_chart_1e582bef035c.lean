-- Prove2me | Theorems.hex_c2.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_u_chart_1e582bef035c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_u_chart_1e582bef035c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:40:24.971079+00:00
-- url     : https://prove2.me/theorems/c22a504d-30e2-463c-88a1-4d36692b4080
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh u chart 1e582bef035c: P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh u chart 1e582bef035c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh u chart 1e582bef035c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free bounded Psh u chart 1e582bef035c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L29-L32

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_u_chart_1e582bef035c {j : Fin B.N} {x : X} (hx : x ∈ B.mid j) :
    B.u j (B.chart j x) = B.q j (B.chart j x) + B.ph x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«boundedPsh_u_chart» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_u_chart_1e582bef035c
