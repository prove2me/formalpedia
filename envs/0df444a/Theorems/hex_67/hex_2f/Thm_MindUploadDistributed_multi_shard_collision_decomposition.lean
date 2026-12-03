-- Prove2me | Theorems.hex_67.hex_2f.Thm_MindUploadDistributed_multi_shard_collision_decomposition
-- name    : MindUploadDistributed.multi_shard_collision_decomposition
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:03.177766+00:00
-- url     : https://prove2.me/theorems/672fd737-1b55-557b-bbd3-f60308e17d47
-- title:
--   Exact collision decomposition for an arbitrary finite histogram reduction
-- statement:
--   Let B be a finite set of bins, let n be a natural number, and let x_i(b) be the natural-number count in bin b of accepted shard i, for 0 ≤ i < n. Then
--
--   $$\sum_{b\in B}\binom{\sum_{i=0}^{n-1}x_i(b)}{2}
--   =\sum_{i=0}^{n-1}\sum_{b\in B}\binom{x_i(b)}{2}
--   +\sum_{i=0}^{n-1}\sum_{j=0}^{i-1}\sum_{b\in B}x_i(b)x_j(b).$$
--
--   Each unordered pair is counted either inside one shard or across a unique pair of distinct shards. In the cross-shard term, j<i counts each shard pair once.
--
--   This is the counting invariant for the reduction phase of `_distributed` in the pinned source: `combined.update(accepted)` adds the bin counts, `within` accumulates the within-shard pair counts, and `all_pairs - within` is therefore exactly the displayed cross-shard sum. The inputs are the histograms after one has been accepted per shard.
--
--   The identity holds for every finite bin set and every finite shard count. It includes the empty reduction and the one-shard case, where the cross-shard sum is empty. It generalizes the binary merge identity to the entire histogram reduction.
-- source:
--   https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/participation/tasks.py#L207-L236

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
set_option autoImplicit false

theorem MindUploadDistributed.multi_shard_collision_decomposition
    {B : Type} [Fintype B] (n : ℕ) (x : ℕ → B → ℕ) :
    (∑ b, (∑ i ∈ Finset.range n, x i b).choose 2) =
      (∑ i ∈ Finset.range n, ∑ b, (x i b).choose 2) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, ∑ b, x i b * x j b := by sorry
