-- Prove2me | Theorems.hex_89.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sum_pow_card_of_sq_eq_zero_47b8eab5813d
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_sum_pow_card_of_sq_eq_zero_47b8eab5813d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:43:22.010964+00:00
-- url     : https://prove2.me/theorems/89fbfaa0-da84-5149-9fbb-e0ae9771f814
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles sum pow card of sq eq zero 47b8eab5813d: P2 M Ground Theory Heights  Heights Flag Bundles sum pow card of sq eq zero 47b8eab5813d
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles sum pow card of sq eq zero 47b8eab5813d construction uses the P2 M Ground Theory Heights  Heights Flag Bundles sum pow card of sq eq zero 47b8eab5813d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PTopPowerDiagonal.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PTopPowerDiagonal.lean#L17-L31

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_66.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PTopPowerDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_sum_pow_card_of_sq_eq_zero_47b8eab5813d {S ι : Type*} [CommRing S] [DecidableEq ι] (x : ι → S)
    (hx : ∀ j, x j ^ 2 = 0) (s : Finset ι) :
    (∑ j ∈ s, x j) ^ (s.card + 1) = 0 ∧
      (∑ j ∈ s, x j) ^ s.card = (s.card.factorial : S) * ∏ j ∈ s, x j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«sum_pow_card_of_sq_eq_zero» := P2M_GroundTheory_Heights__Heights_FlagBundles_sum_pow_card_of_sq_eq_zero_47b8eab5813d
