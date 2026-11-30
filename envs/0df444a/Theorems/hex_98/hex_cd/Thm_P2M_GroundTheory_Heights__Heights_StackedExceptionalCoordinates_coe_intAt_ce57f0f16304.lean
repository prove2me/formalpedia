-- Prove2me | Theorems.hex_98.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_coe_intAt_ce57f0f16304
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_coe_intAt_ce57f0f16304
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:22.876153+00:00
-- url     : https://prove2.me/theorems/98cd7f13-ebd7-5000-a477-253c11c304b1
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates coe int At ce57f0f16304: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates coe int At ce57f0f16304
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates coe int At ce57f0f16304 construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates coe int At ce57f0f16304 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L105-L106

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

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_coe_intAt_ce57f0f16304 (F : HermLattice K i) (w : Fin i → K) (hw : w ∈ F.lattice) (φ : dualLattice F) :
    algebraMap (𝓞 K) K (intAt F w hw φ) = (φ : Fin i → K) ⬝ᵥ w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«coe_intAt» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_coe_intAt_ce57f0f16304
