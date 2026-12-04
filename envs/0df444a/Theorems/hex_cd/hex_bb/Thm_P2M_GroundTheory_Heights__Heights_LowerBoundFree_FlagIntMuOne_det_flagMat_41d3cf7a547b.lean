-- Prove2me | Theorems.hex_cd.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_flagMat_41d3cf7a547b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_flagMat_41d3cf7a547b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:27.574769+00:00
-- url     : https://prove2.me/theorems/cdbb4f8a-1ca5-524b-afa1-6a48ada7217b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det flag Mat 41d3cf7a547b: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det flag Mat 41d3cf7a547b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det flag Mat 41d3cf7a547b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det flag Mat 41d3cf7a547b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L102-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L102-L128

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_flagMat_41d3cf7a547b (j m : ℕ) :
    (flagMat j m).det = (-1) ^ (j * m) * ∏ i : Fin m, ((i : ℕ).factorial : ℚ) / ((j + i : ℕ).factorial : ℚ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«det_flagMat» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_flagMat_41d3cf7a547b
