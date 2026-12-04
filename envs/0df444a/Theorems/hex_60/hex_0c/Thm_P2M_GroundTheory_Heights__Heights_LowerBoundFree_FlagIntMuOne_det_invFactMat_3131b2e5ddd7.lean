-- Prove2me | Theorems.hex_60.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_invFactMat_3131b2e5ddd7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_invFactMat_3131b2e5ddd7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:50:06.052066+00:00
-- url     : https://prove2.me/theorems/600c611f-6725-45d0-9b6c-5521f329c134
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det inv Fact Mat 3131b2e5ddd7: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det inv Fact Mat 3131b2e5ddd7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det inv Fact Mat 3131b2e5ddd7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One det inv Fact Mat 3131b2e5ddd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L26-L45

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_invFactMat_3131b2e5ddd7 (j m : ℕ) :
    (invFactMat j m).det = ∏ i : Fin m, ((i : ℕ).factorial : ℚ) / ((j + i : ℕ).factorial : ℚ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«det_invFactMat» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_invFactMat_3131b2e5ddd7
