-- Prove2me | Theorems.hex_5c.hex_4f.Thm_SensitivityCampaign_signedOrdinary145
-- name    : SensitivityCampaign.signedOrdinary145
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:16:40.506074+00:00
-- url     : https://prove2.me/theorems/5c4f15f8-7be9-531a-9ecf-a18b7af41ce0
-- title:
--   Ordinary coherence cap for the 145-group signed tournament
-- statement:
--   Every coherent set in the specified signed cyclic tournament has size at most 8.
-- source:
--   Finite signed-tournament lemma used in the block-sensitivity versus sensitivity separation.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

theorem SensitivityCampaign.signedOrdinary145
    (label : ZMod 145 → Option Bool)
    (given : ∀ d, label d =
      if decide (0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0 / 2^(2*d.val) % 2 = 1) then some false
      else if decide (0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0 / 2^(2*d.val+1) % 2 = 1) then some true else none)
    (S : Finset (ZMod 145 × Bool))
    (coherent : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      label (y.1-x.1) = some y.2 ∨ label (x.1-y.1) = some x.2) :
    S.card ≤ 8 := by sorry
