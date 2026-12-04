-- Prove2me | Theorems.hex_62.hex_9d.Thm_DynStrings_Supplement_fusion_split_schedule_slack
-- name    : DynStrings.Supplement.fusion_split_schedule_slack
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T13:51:14.354904+00:00
-- url     : https://prove2.me/theorems/629d107b-f791-5bbe-ae65-f006d8229690
-- title:
--   Bound the work and occupancy of an incremental fusion-tree split
-- statement:
--   For a node split with two sides initially of size twice the minimum degree, five copies of unseen records per update round suffice to finish in at most one minimum degree of rounds. This holds while source updates add at most one record per round, and each side changes size by at most one. The source can be retained at capacity five times the minimum degree, and each final side meets the minimum degree.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

theorem DynStrings.Supplement.fusion_split_schedule_slack (left right unseen afterUpdate : ℕ → ℕ) (degree : ℕ)
    (leftStart : left 0 = 2 * degree) (rightStart : right 0 = 2 * degree)
    (backlogStart : unseen 0 ≤ left 0 + right 0)
    (leftStep : ∀ t < degree, left (t + 1) ≤ left t + 1 ∧ left t ≤ left (t + 1) + 1)
    (rightStep : ∀ t < degree, right (t + 1) ≤ right t + 1 ∧ right t ≤ right (t + 1) + 1)
    (sizeStep : ∀ t < degree, left (t + 1) + right (t + 1) ≤ left t + right t + 1)
    (update : ∀ t < degree, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < degree, unseen (t + 1) ≤ afterUpdate t - 5) :
    unseen degree = 0 ∧ degree ≤ left degree ∧ degree ≤ right degree ∧
      ∀ t ≤ degree, left t + right t ≤ 5 * degree := by
  sorry
