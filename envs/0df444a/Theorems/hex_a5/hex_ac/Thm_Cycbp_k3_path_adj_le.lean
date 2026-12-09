-- Prove2me | Theorems.hex_a5.hex_ac.Thm_Cycbp_k3_path_adj_le
-- name    : Cycbp.k3_path_adj_le
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:39:48.73947+00:00
-- url     : https://prove2.me/theorems/a5ac8336-3d37-5c58-be72-4373ca62517b
-- title:
--   Triangle process on the path $P_n$: edges of $G_i$ join vertices at distance at most $2^i$
-- statement:
--   Let $n\ge 0$ and let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, in which $j$ and $j+1$ are adjacent for $0\le j<n-1$. Let $(G_i)_{i\ge 0}$ be the triangle process started at $G_0=P_n$ (the path-based $C_3$-process, `Cycbp.proc 3`): $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ with $x\neq y$ such that $G_i$ contains a path $x\,z\,y$ on three vertices. Then for every $i\ge0$ and all vertices $x,y\in\{0,\dots,n-1\}$,
--
--   $$
--   xy \in E(G_i) \implies |x-y| \le 2^i ,
--   $$
--
--   stated in the Lean as the two inequalities $x\le y+2^i$ and $y\le x+2^i$.
--
--   This is a support lemma for the lower bound in the case $k=3$ of Theorem 1.2: it shows that the pair $\{0,n-1\}$ is not yet an edge after fewer than $\lceil\log_2(n-1)\rceil$ rounds, so the path $P_n$ needs at least that many rounds.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib

namespace Cycbp

open SimpleGraph

theorem k3_path_adj_le (n : ℕ) : ∀ (i : ℕ) (x y : Fin n), (proc 3 (pathGraph n) i).Adj x y →
    x.val ≤ y.val + 2 ^ i ∧ y.val ≤ x.val + 2 ^ i := by sorry

end Cycbp
