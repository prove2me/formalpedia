-- Prove2me | Theorems.hex_66.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_mul_not_mem_6205dfac80ae
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_mul_not_mem_6205dfac80ae
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:46:12.013211+00:00
-- url     : https://prove2.me/theorems/66c70b71-bebf-486b-8ea7-0b7ba7d5bfa3
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists mul not mem 6205dfac80ae: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists mul not mem 6205dfac80ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists mul not mem 6205dfac80ae construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates exists mul not mem 6205dfac80ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L52-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L52-L73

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_mul_not_mem_6205dfac80ae {𝔪 : Ideal (𝓞 K)} (hmax : 𝔪.IsMaximal) {u : K}
    (hint : ∀ m ∈ 𝔪, algebraMap (𝓞 K) K m * u ∈ (algebraMap (𝓞 K) K).range)
    (hu : u ∉ (algebraMap (𝓞 K) K).range) :
    ∃ m ∈ 𝔪, ∃ β : 𝓞 K, algebraMap (𝓞 K) K m * u = algebraMap (𝓞 K) K β ∧ β ∉ 𝔪 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«exists_mul_not_mem» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_exists_mul_not_mem_6205dfac80ae
