-- Prove2me | Theorems.hex_d9.hex_7b.Thm_Cycbp_IsPathFn_interior
-- name    : Cycbp.IsPathFn.interior
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:24:11.000238+00:00
-- url     : https://prove2.me/theorems/d97b3c97-57f6-5d34-b275-ae029976c6c0
-- title:
--   An inner vertex of a path with only two possible neighbours
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$, let $k$ be a natural number, $x, y \in V$, and let $f$ be a path function of $G$ on $k$ vertices from $x$ to $y$; here a *path function* (`Cycbp.IsPathFn`) of $G$ on $k$ vertices from $x$ to $y$ is a map $f:\mathbb N\to V$ with $k \ge 1$, $f(0) = x$, $f(k-1) = y$, $f(t)$ adjacent to $f(t+1)$ in $G$ for all $t + 1 < k$, and $f(0),\dots,f(k-1)$ pairwise distinct; in other words, $f(0), f(1), \dots, f(k-1)$ lists the vertices of a simple path from $x$ to $y$.
--
--   Let $i$ be an index of an inner vertex, $0 < i$ and $i + 1 < k$, and let $a, b \in V$ be such that every neighbour of $f(i)$ in $G$ is equal to $a$ or to $b$. Then
--
--   $$
--   \bigl(f(i-1) = a \text{ and } f(i+1) = b\bigr) \quad\text{or}\quad \bigl(f(i-1) = b \text{ and } f(i+1) = a\bigr).
--   $$
--
--   That is, the two path-neighbours of $f(i)$ are exactly $a$ and $b$. This is a support lemma used for paths in graphs with few edges (such as cycles) in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem IsPathFn.interior {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) {i : ℕ}
    (hi0 : 0 < i) (hik : i + 1 < k) {a b : V} (hN : ∀ w, G.Adj (f i) w → w = a ∨ w = b) :
    (f (i - 1) = a ∧ f (i + 1) = b) ∨ (f (i - 1) = b ∧ f (i + 1) = a) := by sorry

end Cycbp
