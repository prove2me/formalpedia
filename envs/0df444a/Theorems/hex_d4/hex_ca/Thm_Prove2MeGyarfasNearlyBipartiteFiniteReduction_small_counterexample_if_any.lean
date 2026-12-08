-- Prove2me | Theorems.hex_d4.hex_ca.Thm_Prove2MeGyarfasNearlyBipartiteFiniteReduction_small_counterexample_if_any
-- name    : Prove2MeGyarfasNearlyBipartiteFiniteReduction.small_counterexample_if_any
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:36:31.176155+00:00
-- url     : https://prove2.me/theorems/d4ca5dc3-638b-5806-8418-50c4e361989d
-- title:
--   Any counterexample gives one with at most 330 vertices
-- statement:
--   If some finite simple graph has an independent t-set inside every 2t-set and cannot be made bipartite by deleting at most five vertices, another simple graph of order at most 330 has both properties. [Original source](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i1r8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gyarfas-nearly-bipartite/finite.md)
-- source:
--   Gyárfás, Conjecture 1 and Theorem 1, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i1r8

import Definitions.hex_d2.hex_9b.Def_Prove2MeGyarfasNearlyBipartiteFiniteReduction

open Prove2MeGyarfasNearlyBipartiteFiniteReduction

open scoped BigOperators

theorem Prove2MeGyarfasNearlyBipartiteFiniteReduction.small_counterexample_if_any :
    (∃ n : ℕ, ∃ G : SimpleGraph (Fin n), NearlyBipartite G ∧ ¬ DeleteFive G) →
    ∃ n : ℕ, n ≤ 330 ∧ ∃ G : SimpleGraph (Fin n), NearlyBipartite G ∧ ¬ DeleteFive G := by sorry
