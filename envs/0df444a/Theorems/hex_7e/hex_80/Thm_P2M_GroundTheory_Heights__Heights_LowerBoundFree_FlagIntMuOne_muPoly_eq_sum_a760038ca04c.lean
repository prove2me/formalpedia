-- Prove2me | Theorems.hex_7e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_muPoly_eq_sum_a760038ca04c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_muPoly_eq_sum_a760038ca04c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:49:44.60236+00:00
-- url     : https://prove2.me/theorems/7e80349e-8a91-5125-a53e-26f3da83fe41
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One mu Poly eq sum a760038ca04c: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One mu Poly eq sum a760038ca04c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One mu Poly eq sum a760038ca04c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One mu Poly eq sum a760038ca04c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneCoeff.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneCoeff.lean#L36-L41

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Definitions.hex_61.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneCoeff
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
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_muPoly_eq_sum_a760038ca04c (N j : ℕ) :
    muPoly Unit N j = ∑ p, (if (p.2 : ℕ) < j then (0 : ℚ) else 1) • X p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«muPoly_eq_sum» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_muPoly_eq_sum_a760038ca04c
