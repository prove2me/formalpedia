-- Prove2me | Theorems.hex_74.hex_54.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_ann_0ca7d8c8cc60
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_ann_0ca7d8c8cc60
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:11.454809+00:00
-- url     : https://prove2.me/theorems/745457c7-bd05-56f9-852e-a96126cb4e15
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem ann 0ca7d8c8cc60: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem ann 0ca7d8c8cc60
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem ann 0ca7d8c8cc60 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates mem ann 0ca7d8c8cc60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L19-L20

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_ann_0ca7d8c8cc60 {L : Submodule (𝓞 K) (Fin i → K)} {y : Fin i → K} {μ : 𝓞 K} :
    μ ∈ ann L y ↔ μ • y ∈ L := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«mem_ann» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_mem_ann_0ca7d8c8cc60
