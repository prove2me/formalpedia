-- Prove2me | Theorems.hex_5c.hex_5e.Thm_SensitivityCampaign_signedSources181
-- name    : SensitivityCampaign.signedSources181
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:16:39.736983+00:00
-- url     : https://prove2.me/theorems/5c5eca7a-2d08-59a7-83ce-399d9b8f8e51
-- title:
--   Source coherence caps for the 181-group signed tournament
-- statement:
--   Every coherent set in the specified tournament has size at most 7, 5, or 4 with one, two, or three distinct sources, respectively.
-- source:
--   Finite signed-tournament lemma used in the block-sensitivity versus sensitivity separation.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

theorem SensitivityCampaign.signedSources181
    (label : ZMod 181 → Option Bool)
    (given : ∀ d, label d =
      if decide (0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200 / 2^(2*d.val) % 2 = 1) then some false
      else if decide (0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200 / 2^(2*d.val+1) % 2 = 1) then some true else none)
    (S : Finset (ZMod 181 × Bool))
    (coherent : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      label (y.1-x.1) = some y.2 ∨ label (x.1-y.1) = some x.2) :
    ∀ X : Finset (ZMod 181),
      (∀ x ∈ X, ∀ y ∈ S, label (y.1-x) = some y.2) →
      (X.Nonempty → S.card ≤ 7) ∧ (2 ≤ X.card → S.card ≤ 5) ∧
      (3 ≤ X.card → S.card ≤ 4) := by sorry
