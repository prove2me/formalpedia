-- Prove2me | Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
-- name    : Cycbp.IsPathFn.hasKPath
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:28:36.963926+00:00
-- url     : https://prove2.me/theorems/84d9d2c6-6ec7-56f7-aee4-1a56d844d832
-- title:
--   A path function on $k$ vertices yields a simple path on $k$ vertices
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$, let $k$ be a natural number, $x, y \in V$ and $f : \mathbb N \to V$. Here a *path function* (`Cycbp.IsPathFn`) of $G$ on $m$ vertices from $x$ to $y$ is a map $f:\mathbb N\to V$ with $m \ge 1$, $f(0) = x$, $f(m-1) = y$, $f(t)$ adjacent to $f(t+1)$ in $G$ for all $t + 1 < m$, and $f(0),\dots,f(m-1)$ pairwise distinct; in other words, $f(0), f(1), \dots, f(m-1)$ lists the vertices of a simple path from $x$ to $y$.
--
--   If $f$ is a path function of $G$ on $k$ vertices from $x$ to $y$, then $G$ has a $k$-path from $x$ to $y$ (`Cycbp.HasKPath`): there is a walk $p$ from $x$ to $y$ in $G$ which is a path (no repeated vertices) and has
--
--   $$
--   \operatorname{length}(p) + 1 = k .
--   $$
--
--   Paths on exactly $k$ vertices are what trigger new edges in the $C_k$-bootstrap process, so this lemma converts the function presentation of a path into the form used by the definition of the process. It is a support lemma in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem IsPathFn.hasKPath {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    HasKPath G k x y := by sorry

end Cycbp
