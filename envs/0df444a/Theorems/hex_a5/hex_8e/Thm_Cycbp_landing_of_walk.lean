-- Prove2me | Theorems.hex_a5.hex_8e.Thm_Cycbp_landing_of_walk
-- name    : Cycbp.landing_of_walk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:28:56.275582+00:00
-- url     : https://prove2.me/theorems/a58ec9fa-749f-57cd-b7c3-b33c3e4b7aa3
-- title:
--   Landing paths: from a walk inside $M$ ending in $W$ to a short path into $W$
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$ with decidable equality, and let $M, W$ be finite sets of vertices. Here a *path function* (`Cycbp.IsPathFn`) of $G$ on $m$ vertices from $x$ to $y$ is a map $f:\mathbb N\to V$ with $m \ge 1$, $f(0) = x$, $f(m-1) = y$, $f(t)$ adjacent to $f(t+1)$ in $G$ for all $t + 1 < m$, and $f(0),\dots,f(m-1)$ pairwise distinct; in other words, $f(0), f(1), \dots, f(m-1)$ lists the vertices of a simple path from $x$ to $y$.
--
--   Let $u \in W$ and let $w$ be a walk in $G$ from a vertex $z$ to $u$ all of whose vertices lie in $M$. Then there exist a natural number $\ell$, a map $a : \mathbb N \to V$ and a vertex $u' \in V$ such that
--
--   1. $a$ is a path function of $G$ on $\ell + 1$ vertices from $z$ to $u'$, i.e. $z = a_0, a_1, \dots, a_\ell = u'$ is a simple path in $G$;
--   2. $u' \in W$;
--   3. $a_t \in M$ and $a_t \notin W$ for every $t < \ell$;
--   4. $\ell \le |M \setminus W|$.
--
--   So the path reaches $W$ for the first time at its last vertex, and its length is bounded by the number of vertices of $M$ outside $W$. This is part of the walk infrastructure for the extraction lemma in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

variable [DecidableEq V]

theorem landing_of_walk (M W : Finset V) {z u : V} (hu : u ∈ W) (w : G.Walk z u)
    (hw : ∀ v ∈ w.support, v ∈ M) :
    ∃ (ℓ : ℕ) (a : ℕ → V) (u' : V), IsPathFn G (ℓ + 1) a z u' ∧ u' ∈ W ∧
      (∀ t, t < ℓ → a t ∈ M ∧ a t ∉ W) ∧ ℓ ≤ (M \ W).card := by sorry

end Cycbp
