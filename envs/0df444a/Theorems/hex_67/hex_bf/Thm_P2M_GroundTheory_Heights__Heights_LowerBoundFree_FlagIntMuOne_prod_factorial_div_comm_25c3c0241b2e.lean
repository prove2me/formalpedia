-- Prove2me | Theorems.hex_67.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_prod_factorial_div_comm_25c3c0241b2e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_prod_factorial_div_comm_25c3c0241b2e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:43.440507+00:00
-- url     : https://prove2.me/theorems/67bf55f5-9a98-4aa6-a7f0-4e51f69ef039
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One prod factorial div comm 25c3c0241b2e: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One prod factorial div comm
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One prod factorial div comm 25c3c0241b2e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One prod factorial div comm 25c3c0241b2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneDet.lean#L47-L58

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_prod_factorial_div_comm_25c3c0241b2e (j m : ℕ) :
    ∏ i : Fin m, ((i : ℕ).factorial : ℚ) / ((j + i : ℕ).factorial : ℚ) =
      ∏ i : Fin j, ((i : ℕ).factorial : ℚ) / ((m + i : ℕ).factorial : ℚ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«prod_factorial_div_comm» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_prod_factorial_div_comm_25c3c0241b2e
