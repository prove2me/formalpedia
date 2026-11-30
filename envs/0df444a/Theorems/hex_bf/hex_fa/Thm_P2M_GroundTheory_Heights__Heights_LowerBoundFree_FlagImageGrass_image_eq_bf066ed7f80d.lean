-- Prove2me | Theorems.hex_bf.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_image_eq_bf066ed7f80d
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_image_eq_bf066ed7f80d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:49:48.436958+00:00
-- url     : https://prove2.me/theorems/bffa9998-7c02-55c9-b1c0-deb2aef601af
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass image eq bf066ed7f80d: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass image eq bf066ed7f80d
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass image eq bf066ed7f80d construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass image eq bf066ed7f80d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L170-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L170-L178

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_image_eq_bf066ed7f80d (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    imageZ (grFlV Ψ N j hj hjN) (PFl Ψ N) = mCoordIdeal (yFl Ψ N ∘ grFlV Ψ N j hj hjN) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«image_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_image_eq_bf066ed7f80d
