-- Prove2me | Theorems.hex_8f.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_Ioo_of_eventually_nhdsGT_b289e5708278
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_Ioo_of_eventually_nhdsGT_b289e5708278
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:42.347935+00:00
-- url     : https://prove2.me/theorems/8f4ed57e-193c-5182-a1c6-222d3b738d98
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free exists Ioo of eventually nhds GT b289e5708278: P2 M Ground Theory Heights  Heights Lower Bound Free exists Ioo of eventually nhds GT b289e5708278
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free exists Ioo of eventually nhds GT b289e5708278 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free exists Ioo of eventually nhds GT b289e5708278 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/RegWeightLimits.lean#L19-L22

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_Ioo_of_eventually_nhdsGT_b289e5708278 {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → p t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«exists_Ioo_of_eventually_nhdsGT» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_exists_Ioo_of_eventually_nhdsGT_b289e5708278
