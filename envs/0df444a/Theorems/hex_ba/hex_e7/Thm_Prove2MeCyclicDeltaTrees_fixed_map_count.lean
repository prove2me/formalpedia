-- Prove2me | Theorems.hex_ba.hex_e7.Thm_Prove2MeCyclicDeltaTrees_fixed_map_count
-- name    : Prove2MeCyclicDeltaTrees.fixed_map_count
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:35:24.846483+00:00
-- url     : https://prove2.me/theorems/bae74df9-8d98-54ff-9102-f278dfeeb43b
-- title:
--   Tree count for every fixed map and all admissible sizes
-- statement:
--   Let k≥2 and r≥1, and fix any map f from the nonroot vertices to the r subset labels. For every vector p of membership counts, the number of ordered r-tuples of proper subsets with counts p for which all cyclic delta orbits reach the root equals the number of proper-subset tuples with the same counts and length r−1. [Original source](https://doi.org/10.37236/4954) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/bernardi-morales-delta/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/BernardiMorales.lean)
-- source:
--   Bernardi and Morales, Some probabilistic trees with algebraic roots, Conjecture 27, https://doi.org/10.37236/4954

import Definitions.hex_99.hex_ea.Def_Prove2MeCyclicDeltaTrees

open Prove2MeCyclicDeltaTrees

open scoped BigOperators

theorem Prove2MeCyclicDeltaTrees.fixed_map_count (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (p : Fin k → ℕ)
    (f : Fin (k-1) → Fin r) :
    treeCount p f = profileCount p (r-1) := by sorry
