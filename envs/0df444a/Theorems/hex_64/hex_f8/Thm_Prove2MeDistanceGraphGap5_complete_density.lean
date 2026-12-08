-- Prove2me | Theorems.hex_64.hex_f8.Thm_Prove2MeDistanceGraphGap5_complete_density
-- name    : Prove2MeDistanceGraphGap5.complete_density
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:24:06.553643+00:00
-- url     : https://prove2.me/theorems/64f89ef6-f1fd-5532-ac41-75aff75628c0
-- title:
--   Exact independence and circle values over the full family
-- statement:
--   For every positive integer k, the maximal upper density avoiding differences 1, k and k+5 equals the stated table, and so does the optimal circle value with those three labels. [Original source](https://arxiv.org/pdf/1401.7183#page=34) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/distance-graph-densities/CLASSIFICATION.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/distance-graph-densities/LEAN.md)
-- source:
--   Carraher, Galvin, Hartke, Radcliffe and Stolee, Conjecture 38 in the arXiv preprint, https://arxiv.org/pdf/1401.7183#page=34

import Definitions.hex_a0.hex_5a.Def_Prove2MeDistanceGraphGap5

open Prove2MeDistanceGraphGap5

open scoped BigOperators

theorem Prove2MeDistanceGraphGap5.complete_density (k : ℕ) (_hk : 1 ≤ k) :
    packing k 5 = densityFormula k ∧ circle k 5 = densityFormula k := by sorry
