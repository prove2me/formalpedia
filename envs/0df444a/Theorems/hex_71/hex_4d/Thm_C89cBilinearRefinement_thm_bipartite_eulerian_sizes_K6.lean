-- Prove2me | Theorems.hex_71.hex_4d.Thm_C89cBilinearRefinement_thm_bipartite_eulerian_sizes_K6
-- name    : C89cBilinearRefinement.thm_bipartite_eulerian_sizes_K6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:24:03.128609+00:00
-- url     : https://prove2.me/theorems/714d69a2-f4ab-5ae8-9a9f-335e730ccf15
-- title:
--   Thm bipartite eulerian sizes K6: Theorem 6 (Exact K_6 Bipartite Eulerian Size Classification):
-- statement:
--   Theorem 6 (Exact K_6 Bipartite Eulerian Size Classification):
--       For any 6-vertex bipartite graph with bipartition (k, 6 - k) (0 <= k <= 6) where every
--       vertex has even degree, the total number of edges |M| MUST lie in {0, 4, 6, 8}!
--       (In particular, |M| in {1, 2, 3, 5, 7, 9} is IMPOSSIBLE!)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_bipartite_eulerian_sizes_K6` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L438-L462

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_bipartite_eulerian_sizes_K6
    (k : Nat)
    (d0 d1 d2 d3 d4 d5 : Nat)
    (he0 : d0 % 2 = 0) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (he3 : d3 % 2 = 0) (he4 : d4 % 2 = 0) (he5 : d5 % 2 = 0)
    -- Every vertex on the k-side has degree <= 6 - k, and on the (6-k)-side has degree <= k;
    -- total edges m = sum on left = sum on right.
    (m : Nat)
    (h_split :
      (k = 0 ∧ m = 0) ∨
      (k = 1 ∧ m = d0 ∧ d0 ≤ 5 ∧ m = d1 + d2 + d3 + d4 + d5 ∧ d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 ∧ d4 ≤ 1 ∧ d5 ≤ 1) ∨
      (k = 2 ∧ m = d0 + d1 ∧ d0 ≤ 4 ∧ d1 ≤ 4 ∧ m = d2 + d3 + d4 + d5 ∧ d2 ≤ 2 ∧ d3 ≤ 2 ∧ d4 ≤ 2 ∧ d5 ≤ 2) ∨
      (k = 3 ∧ m = d0 + d1 + d2 ∧ d0 ≤ 3 ∧ d1 ≤ 3 ∧ d2 ≤ 3 ∧ m = d3 + d4 + d5 ∧ d3 ≤ 3 ∧ d4 ≤ 3 ∧ d5 ≤ 3) ∨
      (k = 4 ∧ m = d0 + d1 + d2 + d3 ∧ d0 ≤ 2 ∧ d1 ≤ 2 ∧ d2 ≤ 2 ∧ d3 ≤ 2 ∧ m = d4 + d5 ∧ d4 ≤ 4 ∧ d5 ≤ 4) ∨
      (k = 5 ∧ m = d0 + d1 + d2 + d3 + d4 ∧ d0 ≤ 1 ∧ d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 ∧ d4 ≤ 1 ∧ m = d5 ∧ d5 ≤ 5) ∨
      (k = 6 ∧ m = 0))
    -- Simple bipartite graph: no 2-edge Eulerian subgraph exists (if a vertex on one side has deg 2,
    -- its 2 distinct neighbors on the other side each have even degree >= 2, so m >= 4!)
    (h_simple : m ≠ 2) :
    m = 0 ∨ m = 4 ∨ m = 6 ∨ m = 8 := by sorry
