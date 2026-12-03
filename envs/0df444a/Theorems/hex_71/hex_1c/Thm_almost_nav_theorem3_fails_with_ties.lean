-- Prove2me | Theorems.hex_71.hex_1c.Thm_almost_nav_theorem3_fails_with_ties
-- name    : almost_nav_theorem3_fails_with_ties
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:33.188906+00:00
-- url     : https://prove2.me/theorems/711c8bb8-eb6b-5f69-b2e6-8b7e811a60f6
-- title:
--   Theorem 3 fails for distances with ties
-- statement:
--   Theorem 3 cannot hold for arbitrary distance functions. Take $n = 20$ points with the discrete metric, $d(p,r) = 1$ for $p \neq r$ (realisable as a regular simplex in Euclidean space), and $\gamma = 1/2$. Then every $\tfrac12$-almost navigable graph $G = (P,E)$ satisfies
--
--   $$|E| \;>\; \frac{4}{1-\gamma}\, n \;=\; 160.$$
--
--   With the discrete metric an edge $(p,s)$ is strictly closer to $r$ only when $s = r$, so $|C_p| \le \deg^+(p)$ and every out-degree must be at least $\lceil 19/2 \rceil = 10$, giving at least $200$ edges. In general such metrics force $\Omega(\gamma n^2)$ edges, so the linear bound needs a no-ties assumption or the weak-progress notion.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Theorem 3 (counterexample to the statement for arbitrary distance functions)

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem almost_nav_theorem3_fails_with_ties :
    ∃ (d : Fin 20 → Fin 20 → ℝ), IsDistance d ∧
      ∀ G : Graph (Fin 20), IsAlmostNavigable d G (1 / 2) →
        4 / (1 - 1 / 2) * (20 : ℝ) < (numEdges G : ℝ) := by
  sorry
