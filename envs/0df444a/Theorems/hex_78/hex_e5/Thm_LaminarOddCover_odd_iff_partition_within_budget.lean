-- Prove2me | Theorems.hex_78.hex_e5.Thm_LaminarOddCover_odd_iff_partition_within_budget
-- name    : LaminarOddCover.odd_iff_partition_within_budget
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:23:24.460272+00:00
-- url     : https://prove2.me/theorems/78e5c29a-6640-597e-bc2d-7f3798d3720c
-- title:
--   Odd cover and partition budgets coincide for laminar finite families
-- statement:
--   Let a finite laminar family of blocks have nonnegative real costs. For every budget and designated finite universe, an odd cover within budget exists if and only if a selection covering each point exactly once within the same budget exists. Thus optimizing odd multiplicity costs no less and no more than optimizing exact partitions.
-- source:
--   Formalized research result, inventory entry P06-12.

import Definitions.hex_c7.hex_18.Def_B66P0612
open LaminarOddCover

theorem LaminarOddCover.odd_iff_partition_within_budget {α : Type*} [DecidableEq α] (family : Finset (Finset α)) (domain : Finset α) (cost : Finset α → ℝ) (hn : ∀ A ∈ family, 0 ≤ cost A) (hlam : LaminarOddCover.Laminar family) (budget : ℝ) : (∃ s ⊆ family, LaminarOddCover.IsOddCover domain s ∧ LaminarOddCover.totalCost cost s ≤ budget) ↔ (∃ s ⊆ family, LaminarOddCover.IsPartitionCover domain s ∧ LaminarOddCover.totalCost cost s ≤ budget) := by sorry
