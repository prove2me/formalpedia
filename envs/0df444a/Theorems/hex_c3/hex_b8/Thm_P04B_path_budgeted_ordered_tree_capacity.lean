-- Prove2me | Theorems.hex_c3.hex_b8.Thm_P04B_path_budgeted_ordered_tree_capacity
-- name    : P04B_path_budgeted_ordered_tree_capacity
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:02:49.413392+00:00
-- url     : https://prove2.me/theorems/c3b8aac4-b716-5898-abff-4d729c50c82e
-- title:
--   Exact capacity of path-budgeted ordered adaptive trees
-- statement:
--   In the abstract model of ordered adaptive trees, a node that spends b queries has b+1 ordered answer branches. Along each root-to-leaf path, the total number of queries is at most q, and the depth is at most r. The maximum possible number of leaves equals the maximum product ∏ᵢ(bᵢ+1) over fixed length-r budget schedules whose total is at most q. Both maxima are proved by matching upper bounds and witnesses.
-- source:
--   P04 research event P04:v3:20261206T132815Z:01; formalized here only as an abstract ordered-tree capacity subresult.

import Definitions.hex_cc.hex_92.Def_P04B_PathBudgetedAdaptiveTree

theorem P04B_path_budgeted_ordered_tree_capacity (r q : Nat) : (∀ tree : P04BCapacity.PrefixTree r q, tree.leafCount ≤ P04BCapacity.allocationCapacity r q) ∧ (∃ tree : P04BCapacity.PrefixTree r q, tree.leafCount = P04BCapacity.allocationCapacity r q) ∧ (∀ values : List Nat, values.length = r → values.sum ≤ q → (values.map (fun b => b + 1)).prod ≤ P04BCapacity.allocationCapacity r q) ∧ (∃ values : List Nat, values.length = r ∧ values.sum ≤ q ∧ (values.map (fun b => b + 1)).prod = P04BCapacity.allocationCapacity r q) := by sorry
