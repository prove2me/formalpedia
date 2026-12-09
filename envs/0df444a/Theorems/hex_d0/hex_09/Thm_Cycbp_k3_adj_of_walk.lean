-- Prove2me | Theorems.hex_d0.hex_09.Thm_Cycbp_k3_adj_of_walk
-- name    : Cycbp.k3_adj_of_walk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:39:20.84648+00:00
-- url     : https://prove2.me/theorems/d0090bb5-3b81-5ebc-b9d7-64264af08001
-- title:
--   Triangle process: a walk of length at most $2^i$ joins vertices that are equal or adjacent in $G_i$
-- statement:
--   Let $V$ be any type of vertices, $G$ a simple graph on $V$ and $i\ge 0$ an integer. Let $(G_j)_{j\ge 0}$ be the triangle process (the path-based $C_3$-process, `Cycbp.proc 3`): starting from $G_0=G$, the graph $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ with $x\neq y$ such that $G_i$ contains a path $x\,z\,y$ on three vertices. Then for all vertices $x,y$ and every walk in $G$ from $x$ to $y$ of length (number of edges) at most $2^i$,
--
--   $$
--   x = y \quad\text{or}\quad xy\in E(G_i).
--   $$
--
--   This is a support lemma for the upper bound in the case $k=3$ of Theorem 1.2, namely that the triangle process on any graph with $n$ vertices stops within $\lceil\log_2(n-1)\rceil$ rounds.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

theorem k3_adj_of_walk {V : Type*} (G : SimpleGraph V) (i : ℕ) :
    ∀ {x y : V} (p : G.Walk x y), p.length ≤ 2 ^ i → x = y ∨ (proc 3 G i).Adj x y := by sorry

end Cycbp
