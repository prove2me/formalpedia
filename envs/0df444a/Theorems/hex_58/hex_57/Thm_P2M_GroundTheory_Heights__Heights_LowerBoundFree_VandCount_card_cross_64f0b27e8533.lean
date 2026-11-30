-- Prove2me | Theorems.hex_58.hex_57.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_cross_64f0b27e8533
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_cross_64f0b27e8533
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:11:46.484208+00:00
-- url     : https://prove2.me/theorems/5857dbc5-aa78-4e03-aa48-c55eb30932ad
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card cross 64f0b27e8533: P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card cross 64f0b27e8533
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card cross 64f0b27e8533 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vand Count card cross 64f0b27e8533 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandCount.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVandCount.lean#L19-L29

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_9c.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandCount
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_cross_64f0b27e8533 (N j : ℕ) (hj : j ≤ N) :
    (Finset.univ.filter (fun ab : Fin N × Fin N => (ab.1 : ℕ) < j ∧ j ≤ (ab.2 : ℕ))).card = j * (N - j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VandCount».«card_cross» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_card_cross_64f0b27e8533
