-- Prove2me | Theorems.hex_7b.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_castAdd_b150664b6fd4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_castAdd_b150664b6fd4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:47:50.994561+00:00
-- url     : https://prove2.me/theorems/7bc607e5-3600-52f6-a4d4-f791ccf89fb9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap cast Add b150664b6fd4: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap cast Add b150664b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap cast Add b150664b6fd4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap cast Add b150664b6fd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L67-L69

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_castAdd_b150664b6fd4 (j m : ℕ) (i : Fin j) : ((blockSwap j m (Fin.castAdd m i) : Fin (j + m)) : ℕ) = m + i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«blockSwap_castAdd» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_castAdd_b150664b6fd4
