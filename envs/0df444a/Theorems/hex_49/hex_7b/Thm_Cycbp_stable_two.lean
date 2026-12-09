-- Prove2me | Theorems.hex_49.hex_7b.Thm_Cycbp_stable_two
-- name    : Cycbp.stable_two
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:08:36.442727+00:00
-- url     : https://prove2.me/theorems/497b3b6c-3aff-5d65-ad5c-de3585b75884
-- title:
--   In a $C_k$-stable graph, an off-cycle vertex sees a whole parity class of a $k$-cycle (even $k$)
-- statement:
--   Let $k\ge 4$ be even and let $S$ be a graph on a vertex set $V$. A graph $S$ is *$C_k$-stable* if one round of the $C_k$-bootstrap process adds nothing, i.e. every pair $x\ne y$ joined by a path on exactly $k$ vertices of $S$ is already an edge of $S$. Assume $S$ is $C_k$-stable, and $c:\{0,\dots,k-1\}\to V$ be injective, and read its indices modulo $k$: for $j\in\mathbb Z$ write $c_j=c(j \bmod k)$. Assume $c$ is a $k$-cycle of the graph, i.e. $c_j$ is adjacent to $c_{j+1}$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is not of the form $c_j$.
--
--   Let $x$ be a vertex off the cycle that is adjacent to $c_j$ for some $j\in\mathbb Z$. Then for every $i\in\mathbb Z$ with $i-j$ even,
--
--   $$
--   x\sim c_i \quad\text{in } S .
--   $$
--
--   (Since $k$ is even, the parity of an index modulo $k$ is well defined.)
--
--   It is one step of the structure analysis of stable graphs for even $k$ (the argument of Lemma 3.5 of Fabian, Morris and Szabó): a connected $C_k$-stable graph with a $k$-cycle on at least $k+1$ vertices contains a spanning complete bipartite graph with both sides of size at least $k/2$, and becomes complete as soon as one side contains an edge. This feeds the even-$k$ upper bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem stable_two {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x : V} (hx : Off c x) {j i : ℤ} (hxj : S.Adj x (cyc hk c j))
    (hij : Even (i - j)) : S.Adj x (cyc hk c i) := by sorry

end Cycbp
