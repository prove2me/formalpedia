-- Prove2me | Theorems.hex_98.hex_2f.Thm_Cycbp_stable_off_adj_cyc
-- name    : Cycbp.stable_off_adj_cyc
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:08:23.94764+00:00
-- url     : https://prove2.me/theorems/982f01e5-0130-58ed-a561-8d5e44989638
-- title:
--   In a connected $C_k$-stable graph every vertex off a $k$-cycle has a neighbour on it
-- statement:
--   Let $k\ge 4$ and let $S$ be a connected graph on a vertex set $V$. A graph $S$ is *$C_k$-stable* if one round of the $C_k$-bootstrap process adds nothing, i.e. every pair $x\ne y$ joined by a path on exactly $k$ vertices of $S$ is already an edge of $S$. Assume $S$ is $C_k$-stable, and $c:\{0,\dots,k-1\}\to V$ be injective, and read its indices modulo $k$: for $j\in\mathbb Z$ write $c_j=c(j \bmod k)$. Assume $c$ is a $k$-cycle of the graph, i.e. $c_j$ is adjacent to $c_{j+1}$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is not of the form $c_j$.
--
--   Then every vertex $u$ off the cycle has a neighbour on the cycle: there is $j\in\mathbb Z$ with
--
--   $$
--   u\sim c_j \quad\text{in } S .
--   $$
--
--   No parity assumption on $k$ is needed.
--
--   It is one step of the structure analysis of stable graphs for even $k$ (the argument of Lemma 3.5 of Fabian, Morris and Szabó): a connected $C_k$-stable graph with a $k$-cycle on at least $k+1$ vertices contains a spanning complete bipartite graph with both sides of size at least $k/2$, and becomes complete as soon as one side contains an edge. This feeds the even-$k$ upper bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem stable_off_adj_cyc {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected) {c : Fin k → V}
    (hc : Function.Injective c) (hcyc : CycOf hk c S) {u : V} (hu : Off c u) :
    ∃ j : ℤ, S.Adj u (cyc hk c j) := by sorry

end Cycbp
