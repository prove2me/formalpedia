-- Prove2me | Theorems.hex_9f.hex_76.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_flagInt_unit_eq_41f9f1b2110c
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_flagInt_unit_eq_41f9f1b2110c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:40.312293+00:00
-- url     : https://prove2.me/theorems/9f76b351-c8f8-40b3-94d3-c04ad53bd9db
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One flag Int unit eq 41f9f1b2110c: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One flag Int unit eq 41f9f1b2110c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One flag Int unit eq 41f9f1b2110c construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One flag Int unit eq 41f9f1b2110c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneCoeff.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneCoeff.lean#L15-L34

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_flagInt_unit_eq_41f9f1b2110c (N : ℕ) (P : RootPoly Unit N) :
    flagInt Unit N P =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℚ) * coeff (rhoPerm N σ) P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«flagInt_unit_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_flagInt_unit_eq_41f9f1b2110c
