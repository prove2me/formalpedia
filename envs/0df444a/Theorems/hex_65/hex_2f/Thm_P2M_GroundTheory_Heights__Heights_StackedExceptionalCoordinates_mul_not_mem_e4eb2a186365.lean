-- Prove2me | Theorems.hex_65.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mul_not_mem_e4eb2a186365
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mul_not_mem_e4eb2a186365
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:27.517132+00:00
-- url     : https://prove2.me/theorems/652f1ef1-ef64-5296-b294-acd30ca54e5e
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mul not mem e4eb2a186365: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mul not mem e4eb2a186365
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mul not mem e4eb2a186365 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mul not mem e4eb2a186365 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L75-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L75-L100

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mul_not_mem_e4eb2a186365 {𝔪 : Ideal (𝓞 K)} (hmax : 𝔪.IsMaximal) {π : 𝓞 K} (hπ : π ∈ 𝔪) (hπ2 : π ∉ 𝔪 ^ 2) {u : K}
    (hint : ∀ m ∈ 𝔪, algebraMap (𝓞 K) K m * u ∈ (algebraMap (𝓞 K) K).range)
    (hu : u ∉ (algebraMap (𝓞 K) K).range) :
    ∀ c : 𝓞 K, algebraMap (𝓞 K) K c = algebraMap (𝓞 K) K π * u → c ∉ 𝔪 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«mul_not_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mul_not_mem_e4eb2a186365
