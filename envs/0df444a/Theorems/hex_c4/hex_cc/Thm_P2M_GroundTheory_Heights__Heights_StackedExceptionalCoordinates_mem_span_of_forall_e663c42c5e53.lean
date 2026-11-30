-- Prove2me | Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_span_of_forall_e663c42c5e53
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_span_of_forall_e663c42c5e53
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:52.010973+00:00
-- url     : https://prove2.me/theorems/c4cca7b5-fe76-5cc0-a31e-82d144ff0f8c
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem span of forall e663c42c5e53: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem span of forall e663c42c5e53
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem span of forall e663c42c5e53 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem span of forall e663c42c5e53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L165-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L165-L197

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_span_of_forall_e663c42c5e53 {𝔪 B : Ideal (𝓞 K)} {π : 𝓞 K} (hπ0 : π ≠ 0) (hB : Ideal.span {π} = 𝔪 * B)
    {φ : Fin i → K} (hφ : ∀ x ∈ F.lattice, ∃ c ∈ 𝔪, algebraMap (𝓞 K) K c = φ ⬝ᵥ x) :
    φ ∈ Submodule.span ℤ {ψ | ∃ c : 𝓞 K, Ideal.Quotient.mk 𝔪 c = 0 ∧ ∃ χ ∈ dualLattice F,
      ψ = algebraMap (𝓞 K) K c • χ} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«mem_span_of_forall» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_span_of_forall_e663c42c5e53
