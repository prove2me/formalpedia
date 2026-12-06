-- Prove2me | Theorems.hex_6e.hex_a8.Thm_PvsNP_triangle_pair_projection_compatibility_iff_disjoint
-- name    : PvsNP.triangle_pair_projection_compatibility_iff_disjoint
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:54:52.44139+00:00
-- url     : https://prove2.me/theorems/6ea8129d-1061-556c-ae83-c890729ae3e9
-- title:
--   Compatibility of three pair projections encodes aligned disjointness
-- statement:
--   Use labels 0, 1, and 2. An input bit selects either 01 or 10 for its first pair projection. The second input bit selects either 12 or 21 for the second pair projection. The last pair always contributes 20. For equal-length inputs a single word realizes the three pair projections exactly when there is no position with two true input bits.
-- source:
--   Directed comparison cycle gadget on three action labels.

import Mathlib

theorem PvsNP.triangle_pair_projection_compatibility_iff_disjoint (left right : List Bool) (sameLength : left.length = right.length) :
    (∃ word : List (Fin 3),
      word.filter (fun i => decide (i ≠ 2)) = left.flatMap (fun b => if b then [0, 1] else [1, 0]) ∧
      word.filter (fun i => decide (i ≠ 0)) = right.flatMap (fun b => if b then [1, 2] else [2, 1]) ∧
      word.filter (fun i => decide (i ≠ 1)) = left.flatMap (fun _ => [2, 0])) ↔
      (true, true) ∉ left.zip right := by sorry
