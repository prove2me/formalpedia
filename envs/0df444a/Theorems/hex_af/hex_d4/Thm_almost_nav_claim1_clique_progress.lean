-- Prove2me | Theorems.hex_af.hex_d4.Thm_almost_nav_claim1_clique_progress
-- name    : almost_nav_claim1_clique_progress
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:33.003737+00:00
-- url     : https://prove2.me/theorems/afd476c6-e162-5167-98e4-af9c310c100b
-- title:
--   Claim 1: a clique gives progress to all non-owned points
-- statement:
--   Let $d$ be a distance on a finite set $P$ such that, for every target $r$, the values $d(x, r)$ are pairwise distinct over $x \in P$ (no ties). Let $G$ be a graph, $S\subseteq P$ and $v\in S$ with an edge from $v$ to every $x \in S\setminus\{v\}$. Then for every $r \notin U_{S,v}$,
--
--   $$r \in C_v,$$
--
--   i.e. $v$ has an out-edge strictly closer to $r$.
--
--   Without the no-ties assumption the conclusion can fail, because a tied neighbour is not strictly closer.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 2.1, observation in Claim 1

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem almost_nav_claim1_clique_progress {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hinj : ∀ r, Function.Injective fun x => d x r)
    (G : Graph V) (S : Finset V) (v : V) (hv : v ∈ S)
    (hclique : ∀ x ∈ S, x ≠ v → x ∈ G v) (r : V) (hr : r ∉ ownedBy d S v) :
    r ∈ progressSet d G v := by
  sorry
