-- Prove2me | Theorems.hex_d5.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_natAdd_b59ed4958f78
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_natAdd_b59ed4958f78
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:47:58.364774+00:00
-- url     : https://prove2.me/theorems/d5ad6b24-540c-4c34-b50b-f7824d5ef8ad
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap nat Add b59ed4958f78: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap nat Add b59ed4958f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap nat Add b59ed4958f78 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One block Swap nat Add b59ed4958f78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L71-L72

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_natAdd_b59ed4958f78 (j m : ℕ) (r : Fin m) : ((blockSwap j m (Fin.natAdd j r) : Fin (j + m)) : ℕ) = r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«blockSwap_natAdd» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_natAdd_b59ed4958f78
