-- Prove2me | Theorems.hex_84.hex_6c.Thm_Cycbp_adj_of_short_oddWalk
-- name    : Cycbp.adj_of_short_oddWalk
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:48:32.579235+00:00
-- url     : https://prove2.me/theorems/846c0fa1-6cae-5278-bd4b-a93af468a0b0
-- title:
--   Pairs joined by a short odd walk are adjacent by time $2+(k+L+2)^2$ (even $k$)
-- statement:
--   Let $k\ge 4$ be even and let $G$ be a connected graph on a finite vertex set $V$ with $|V|\ge k+1$. Here the $C_k$-bootstrap process is the following: from a graph $G$ one round produces the graph $G'$ in which two vertices $x,y$ are adjacent if they are adjacent in $G$, or if $x\neq y$ and $G$ contains a path on exactly $k$ vertices (that is, $k-1$ edges) from $x$ to $y$, so that adding $xy$ closes a copy of $C_k$. Write $G_i$ for the graph after $i$ rounds, with $G_0=G$ (`Cycbp.proc k G i`). Assume the running time $\tau_k(G)$, the least $i$ with $G_i=G_{i+1}$, is positive, i.e. $G$ is not $C_k$-stable.
--
--   Let $x\ne y$ be vertices joined in $G$ by a walk of odd length at most $L$. Then
--
--   $$
--   xy\in E\bigl(G_{\,2+(k+L+2)^2}\bigr).
--   $$
--
--   The time bound depends only on $k$ and $L$, not on the number of vertices.
--
--   In the Lean proof of the even-$k$ upper bound of Theorem 1.2 of Fabian, Morris and Szabó this handles pairs at bounded distance in both the bipartite and non-bipartite branches: for $n$ large the time $2+(k+L+2)^2$ is below $\lceil\log_{k-1}(2n+k^2-5k)\rceil$. It plays the role of the short-distance step of the paper's argument.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

end ShortAux

open ShortAux in
theorem adj_of_short_oddWalk {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V)
    (hτ : 0 < runTime k G) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    {L : ℕ} (hL : w.length ≤ L) :
    (proc k G (2 + (k + L + 2) ^ 2)).Adj x y := by sorry

end Cycbp
