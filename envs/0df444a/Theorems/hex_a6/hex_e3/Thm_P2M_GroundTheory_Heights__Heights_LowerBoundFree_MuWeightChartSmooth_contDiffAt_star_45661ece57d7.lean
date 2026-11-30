-- Prove2me | Theorems.hex_a6.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_star_45661ece57d7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_star_45661ece57d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:57.475378+00:00
-- url     : https://prove2.me/theorems/a6e3f53a-6f06-538f-9996-266ba3d2bbec
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At star 45661ece57d7: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At sta
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At star 45661ece57d7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At star 45661ece57d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ContDiffAtSqrtQuotNormSq.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ContDiffAtSqrtQuotNormSq.lean#L32-L34

import Mathlib
import Definitions.hex_42.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuWeightChartSmooth
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.LowerBoundFree.MuWeightChartSmooth
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {x : F}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_star_45661ece57d7 {f : F → ℂ} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun w => star (f w)) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuWeightChartSmooth».«contDiffAt_star» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_star_45661ece57d7
