-- Prove2me | Theorems.hex_a4.hex_ab.Thm_MindUploadDistributed_cross_shard_collision_merge
-- name    : MindUploadDistributed.cross_shard_collision_merge
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:44:47.863583+00:00
-- url     : https://prove2.me/theorems/a4abf265-8341-53c5-bd8b-19ae6a5f23e2
-- title:
--   Counting cross-shard collisions when reducing synthetic output histograms
-- statement:
--   Let $x_b$ and $y_b$ be the numbers of distinct models with output bin $b$ in two disjoint work units. Merging the histograms yields
--
--   $$\sum_b\binom{x_b+y_b}{2}=\sum_b\binom{x_b}{2}+\sum_b\binom{y_b}{2}+\sum_b x_by_b.$$
--
--   The within-shard terms and the cross-shard term distinguish the contributions that would be missed by summing only local collision counts. This is the binary merge identity underlying the source's synthetic histogram reducer, not a claim about the reliability of reported worker identities.
-- source:
--   https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/participation/tasks.py#L225-L235

import Mathlib
open scoped BigOperators

namespace MindUploadDistributed
theorem cross_shard_collision_merge {B : Type} [Fintype B]
    (x y : B → ℕ) :
    (∑ b, (x b + y b).choose 2) =
      (∑ b, (x b).choose 2) + (∑ b, (y b).choose 2) + ∑ b, x b * y b := by sorry
end MindUploadDistributed
