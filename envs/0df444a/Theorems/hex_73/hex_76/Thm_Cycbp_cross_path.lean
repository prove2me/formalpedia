-- Prove2me | Theorems.hex_73.hex_76.Thm_Cycbp_cross_path
-- name    : Cycbp.cross_path
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:08:48.60988+00:00
-- url     : https://prove2.me/theorems/73767034-a97d-572e-9af2-c82551a69850
-- title:
--   A two-segment $k$-vertex path through an off-cycle vertex creates a chord of the cycle
-- statement:
--   Let $k\ge 1$ and let $G$ be a graph on a vertex set $V$. $c:\{0,\dots,k-1\}\to V$ be injective, and read its indices modulo $k$: for $j\in\mathbb Z$ write $c_j=c(j \bmod k)$. Assume $c$ is a $k$-cycle of the graph, i.e. $c_j$ is adjacent to $c_{j+1}$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is not of the form $c_j$.
--
--   Let $x$ be a vertex off the cycle, let $p\in\mathbb Z$, and let $g$ be a natural number with $1\le g$ and $g+2\le k$. Suppose $x$ is adjacent in $G$ to both $c_{p-g+1}$ and $c_{p+1}$. Then after one round of the $C_k$-bootstrap process (`Cycbp.step k G`, where $x\ne y$ become adjacent if $G$ has a path on exactly $k$ vertices from $x$ to $y$),
--
--   $$
--   c_p\sim c_{p-g-1}.
--   $$
--
--   It is the path construction behind the lemma that, in a $C_k$-stable graph with even $k$, two cycle vertices whose indices differ by an odd number are adjacent. That lemma is one step of the structure analysis of stable graphs for even $k$ (the argument of Lemma 3.5 of Fabian, Morris and Szabó): a connected $C_k$-stable graph with a $k$-cycle on at least $k+1$ vertices contains a spanning complete bipartite graph with both sides of size at least $k/2$, and becomes complete as soon as one side contains an edge. This feeds the even-$k$ upper bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Mathlib.Tactic.LinearCombination

namespace Cycbp

universe u

theorem cross_path {V : Type u} {k : ℕ} (hk : 0 < k) {G : SimpleGraph V} {c : Fin k → V}
    (hc : Function.Injective c) (hcyc : CycOf hk c G) {x : V} (hx : Off c x) {p : ℤ} {g : ℕ}
    (hg1 : 1 ≤ g) (hg : g + 2 ≤ k) (h1 : G.Adj x (cyc hk c (p - g + 1)))
    (h2 : G.Adj x (cyc hk c (p + 1))) : (step k G).Adj (cyc hk c p) (cyc hk c (p - g - 1)) := by sorry

end Cycbp
