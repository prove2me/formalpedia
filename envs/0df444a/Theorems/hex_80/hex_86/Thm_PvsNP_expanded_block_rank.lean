-- Prove2me | Theorems.hex_80.hex_86.Thm_PvsNP_expanded_block_rank
-- name    : PvsNP.expanded_block_rank
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T05:39:22.393125+00:00
-- url     : https://prove2.me/theorems/80861d96-06bf-4ea2-883d-21cbd3cfbf94
-- title:
--   Expansion of whole blocks survives deletion of diagnostic labels
-- statement:
--   Each window owns a set of whole blocks, with at most k blocks per window, and its available labels contain all their neighbors. Assume every block set of size at most k expands by a factor at least r. If all but at most split blocks are covered and the total excluded-label count is at most B, the total remaining label count is at least r times the number of blocks minus r times split minus B.
-- source:
--   The expansion and diagnostic-veto count in the seed-free online MCSP replay bound.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

set_option autoImplicit false

theorem PvsNP.expanded_block_rank {Slot Block Label : Type} [DecidableEq Label]
    (slots : Finset Slot) (blocks : Finset Block) (whole : Slot → Finset Block)
    (neighbors : Block → Finset Label) (available excluded : Slot → Finset Label)
    (k rate split budget : ℕ)
    (covered : blocks.card ≤ split + ∑ i ∈ slots, (whole i).card)
    (localSize : ∀ i ∈ slots, (whole i).card ≤ k)
    (expands : ∀ set : Finset Block, set.card ≤ k →
      rate * set.card ≤ (set.biUnion neighbors).card)
    (owned : ∀ i ∈ slots, (whole i).biUnion neighbors ⊆ available i)
    (deletion : (∑ i ∈ slots, (excluded i).card) ≤ budget) :
    rate * blocks.card ≤ rate * split +
      (∑ i ∈ slots, (available i \ excluded i).card) + budget := by sorry
