-- Prove2me | Theorems.hex_8e.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_zpow_of_ne_928e8547a67b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_zpow_of_ne_928e8547a67b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:50:57.827132+00:00
-- url     : https://prove2.me/theorems/8e75cfe1-c414-5434-913c-7cc31b286331
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At zpow of ne 928e8547a67b: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At zpow of ne 928e8547a67b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At zpow of ne 928e8547a67b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ContDiffAtSqrtQuotNormSq.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ContDiffAtSqrtQuotNormSq.lean#L36-L41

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_zpow_of_ne_928e8547a67b {f : F → ℝ} (hf : ContDiffAt ℝ n f x) (h0 : f x ≠ 0) (m : ℤ) :
    ContDiffAt ℝ n (fun w => f w ^ m) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuWeightChartSmooth».«contDiffAt_zpow_of_ne» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_zpow_of_ne_928e8547a67b
