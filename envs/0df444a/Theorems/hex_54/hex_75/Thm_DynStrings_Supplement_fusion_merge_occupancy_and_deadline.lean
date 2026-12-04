-- Prove2me | Theorems.hex_54.hex_75.Thm_DynStrings_Supplement_fusion_merge_occupancy_and_deadline
-- name    : DynStrings.Supplement.fusion_merge_occupancy_and_deadline
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T19:35:04.971413+00:00
-- url     : https://prove2.me/theorems/5475b6bf-5c29-554c-879d-01b2a16c1a79
-- title:
--   Occupancy and completion deadline for a fusion-node merge
-- statement:
--   The local admission margins leave enough room for one update per round. A fixed copy quota completes the merge by the deadline, including the two cursor completion checks, while both sources retain the minimum occupancy and the combined live rows always fit the replacement.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

theorem DynStrings.Supplement.fusion_merge_occupancy_and_deadline (left right unseen afterUpdate : ℕ → ℕ)
    (degree capacity copies rounds : ℕ)
    (copiesPositive : 1 ≤ copies) (initialLeft : degree + rounds ≤ left 0)
    (initialRight : degree + rounds ≤ right 0)
    (capacitySlack : left 0 + right 0 + rounds ≤ capacity)
    (copySlack : left 0 + right 0 + 2 ≤ (copies - 1) * rounds)
    (backlogStart : unseen 0 ≤ left 0 + right 0 + 2)
    (leftStep : ∀ t < rounds, left t ≤ left (t + 1) + 1)
    (rightStep : ∀ t < rounds, right t ≤ right (t + 1) + 1)
    (sizeStep : ∀ t < rounds, left (t + 1) + right (t + 1) ≤ left t + right t + 1)
    (update : ∀ t < rounds, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < rounds, unseen (t + 1) ≤ afterUpdate t - copies) :
    unseen rounds = 0 ∧ ∀ t ≤ rounds, degree ≤ left t ∧ degree ≤ right t ∧ left t + right t ≤ capacity := by
  sorry
