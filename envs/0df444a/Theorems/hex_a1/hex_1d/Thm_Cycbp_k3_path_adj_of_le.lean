-- Prove2me | Theorems.hex_a1.hex_1d.Thm_Cycbp_k3_path_adj_of_le
-- name    : Cycbp.k3_path_adj_of_le
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:40:00.317787+00:00
-- url     : https://prove2.me/theorems/a11d08c2-2120-5c3e-ae70-41407eead4cf
-- title:
--   Triangle process on the path $P_n$: all pairs at distance at most $2^i$ are edges of $G_i$
-- statement:
--   Let $n\ge 0$ and let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, in which $j$ and $j+1$ are adjacent for $0\le j<n-1$. Let $(G_i)_{i\ge 0}$ be the triangle process started at $G_0=P_n$ (the path-based $C_3$-process, `Cycbp.proc 3`): $G_{i+1}$ is obtained from $G_i$ by adding, simultaneously, every pair $xy$ with $x\neq y$ such that $G_i$ contains a path $x\,z\,y$ on three vertices. Then for every $i\ge0$ and all distinct vertices $x\neq y$ in $\{0,\dots,n-1\}$,
--
--   $$
--   |x-y| \le 2^i \implies xy \in E(G_i),
--   $$
--
--   where the hypothesis is stated in the Lean as the two inequalities $x\le y+2^i$ and $y\le x+2^i$.
--
--   Together with the companion bound (edges of $G_i$ join vertices at distance at most $2^i$), this describes $G_i$ exactly as the set of pairs at distance between $1$ and $2^i$; it is a support lemma for the lower bound in the case $k=3$ of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib

namespace Cycbp

open SimpleGraph

theorem k3_path_adj_of_le (n : ℕ) : ∀ (i : ℕ) (x y : Fin n), x ≠ y →
    x.val ≤ y.val + 2 ^ i → y.val ≤ x.val + 2 ^ i → (proc 3 (pathGraph n) i).Adj x y := by sorry

end Cycbp
