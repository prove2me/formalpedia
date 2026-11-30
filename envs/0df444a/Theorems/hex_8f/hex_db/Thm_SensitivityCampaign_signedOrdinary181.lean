-- Prove2me | Theorems.hex_8f.hex_db.Thm_SensitivityCampaign_signedOrdinary181
-- name    : SensitivityCampaign.signedOrdinary181
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:16:39.869972+00:00
-- url     : https://prove2.me/theorems/8fdb47ec-3b80-4909-8420-24950d2a248e
-- title:
--   Ordinary coherence cap for the 181-group signed tournament
-- statement:
--   Every coherent set in the specified signed cyclic tournament has size at most 9.
-- source:
--   Finite signed-tournament lemma used in the block-sensitivity versus sensitivity separation.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

theorem SensitivityCampaign.signedOrdinary181
    (label : ZMod 181 → Option Bool)
    (given : ∀ d, label d =
      if decide (0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200 / 2^(2*d.val) % 2 = 1) then some false
      else if decide (0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200 / 2^(2*d.val+1) % 2 = 1) then some true else none)
    (S : Finset (ZMod 181 × Bool))
    (coherent : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      label (y.1-x.1) = some y.2 ∨ label (x.1-y.1) = some x.2) :
    S.card ≤ 9 := by sorry
