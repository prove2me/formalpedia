-- Prove2me | Theorems.hex_54.hex_cc.Thm_Cycbp_bridge_up4
-- name    : Cycbp.bridge_up4
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:09:12.982666+00:00
-- url     : https://prove2.me/theorems/54ccbf22-3e92-5bfb-a18a-306dec18d0fd
-- title:
--   Two off-cycle vertices attached at distance $k-3$ along a $k$-cycle become adjacent
-- statement:
--   Let $k\ge 4$ and let $G$ be a graph on a vertex set $V$. $c:\{0,\dots,k-1\}\to V$ be injective, and read its indices modulo $k$: for $j\in\mathbb Z$ write $c_j=c(j \bmod k)$. Assume $c$ is a $k$-cycle of the graph, i.e. $c_j$ is adjacent to $c_{j+1}$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is not of the form $c_j$.
--
--   Let $u\ne v$ be vertices off the cycle and $a\in\mathbb Z$ such that $u\sim c_a$ and $v\sim c_{a+k-3}$ in $G$. Then after one round of the $C_k$-bootstrap process (`Cycbp.step k G`, where $x\ne y$ become adjacent if $G$ has a path on exactly $k$ vertices from $x$ to $y$),
--
--   $$
--   u\sim v .
--   $$
--
--   It is the path construction behind the lemma that, in a $C_k$-stable graph with even $k$, two off-cycle vertices attached to opposite parity classes of the cycle are adjacent. That lemma is one step of the structure analysis of stable graphs for even $k$ (the argument of Lemma 3.5 of Fabian, Morris and Szabó): a connected $C_k$-stable graph with a $k$-cycle on at least $k+1$ vertices contains a spanning complete bipartite graph with both sides of size at least $k/2$, and becomes complete as soon as one side contains an edge. This feeds the even-$k$ upper bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem bridge_up4 {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) {G : SimpleGraph V}
    {c : Fin k → V} (hc : Function.Injective c) (hcyc : CycOf hk c G) {u v : V} (hu : Off c u)
    (hv : Off c v) (huv : u ≠ v) {a : ℤ}
    (ha : G.Adj u (cyc hk c a)) (hb : G.Adj v (cyc hk c (a + k - 3))) : (step k G).Adj u v := by sorry

end Cycbp
