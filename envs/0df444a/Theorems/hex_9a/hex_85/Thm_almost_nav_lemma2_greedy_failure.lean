-- Prove2me | Theorems.hex_9a.hex_85.Thm_almost_nav_lemma2_greedy_failure
-- name    : almost_nav_lemma2_greedy_failure
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:33.712936+00:00
-- url     : https://prove2.me/theorems/9a85d6d2-bc8b-5124-a872-e5d99d17bfe6
-- title:
--   Lemma 2: greedy search can fail on almost navigable graphs
-- statement:
--   Let $k, m \ge 1$, $n = km$ and $\gamma = 1 - 1/k$ (so $(1-\gamma)n = m$ and $1/(1-\gamma) = k$). There are $n$ distinct points $P$ in the Euclidean plane $\mathbb{R}^2$ and a $\gamma$-almost navigable graph $G$ on $P$ such that for every start point $s \in P$, at least
--
--   $$n - k \;=\; n - \frac{1}{1-\gamma}$$
--
--   queries $q\in P$ are never returned by greedy search from $s$, under any tie-breaking.
--
--   So, unlike navigability, almost navigability gives no worst-case guarantee for in-distribution queries.
--
--   **Formalization Note** The paper states the lemma for any $n$ and $\gamma$; its construction needs $(1-\gamma)n$ and $1/(1-\gamma)$ to be integers, which is the case formalized here.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 2.3, Lemma 2

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability
open Classical

theorem almost_nav_lemma2_greedy_failure (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    ∃ (f : Fin (k * m) → EuclideanSpace ℝ (Fin 2)) (G : Graph (Fin (k * m))),
      Function.Injective f ∧
      IsAlmostNavigable (fun x y => dist (f x) (f y)) G (1 - 1 / (k : ℝ)) ∧
      ∀ s, k * m - k ≤ (Finset.univ.filter fun q =>
        ∀ t, GreedyReturns (fun x y => dist (f x) (f y)) G s q t → t ≠ q).card := by
  sorry
