-- Prove2me | Theorems.hex_8b.hex_8f.Thm_SensitivityCampaign_signedSources145
-- name    : SensitivityCampaign.signedSources145
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:16:42.906149+00:00
-- url     : https://prove2.me/theorems/8b8ffd91-bb5f-5851-a0e3-59a97c59b01f
-- title:
--   Source coherence caps for the 145-group signed tournament
-- statement:
--   Every coherent set in the specified tournament has size at most 7, 5, or 4 with one, two, or three distinct sources, respectively.
-- source:
--   Finite signed-tournament lemma used in the block-sensitivity versus sensitivity separation.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

theorem SensitivityCampaign.signedSources145
    (label : ZMod 145 → Option Bool)
    (given : ∀ d, label d =
      if decide (0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0 / 2^(2*d.val) % 2 = 1) then some false
      else if decide (0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0 / 2^(2*d.val+1) % 2 = 1) then some true else none)
    (S : Finset (ZMod 145 × Bool))
    (coherent : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      label (y.1-x.1) = some y.2 ∨ label (x.1-y.1) = some x.2) :
    ∀ X : Finset (ZMod 145),
      (∀ x ∈ X, ∀ y ∈ S, label (y.1-x) = some y.2) →
      (X.Nonempty → S.card ≤ 7) ∧ (2 ≤ X.card → S.card ≤ 5) ∧
      (3 ≤ X.card → S.card ≤ 4) := by sorry
