-- Prove2me | Theorems.hex_99.hex_42.Thm_Cycbp_EvPath_path_up_e
-- name    : Cycbp.EvPath.path_up_e
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:45:41.558912+00:00
-- url     : https://prove2.me/theorems/99426102-8ec2-5eaf-94a1-08527a865b58
-- title:
--   A $k$-vertex path in $P_n^1$ realising the difference $s(k-1)+p-q$ ($s\ge 1$)
-- statement:
--   Let $k\ge 4$ and $n$ be natural numbers. Let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, with edges $\{j,j+1\}$, and let $P_n^i$ denote the graph obtained from $P_n$ after $i$ rounds of the $C_k$-bootstrap process (one round adds every non-edge $xy$, $x\ne y$, whose ends are joined by a path on exactly $k$ vertices of the current graph).
--
--   Let $x,y\in\{0,\dots,n-1\}$ and let $s,p,q$ be natural numbers with $s\ge 1$ and $p+q+s=k-1$. Suppose
--
--   $$
--   y+q=x+s(k-1)+p \qquad\text{and}\qquad x+p+(k-1)<n .
--   $$
--
--   Then $P_n^1$ contains a simple path on exactly $k$ vertices from $x$ to $y$ (`Cycbp.HasKPath (PP k n 1) k x y`). Consequently, if $x\ne y$, the pair $xy$ becomes an edge in round $2$.
--
--   The hypotheses say $y-x=s(k-1)+(p-q)$ with $s\ge1$, i.e. the difference has the shape of an element of the round-two set $S_2$ with $s\ge 1$, and that there is enough room to the right of $x$ inside $\{0,\dots,n-1\}$.
--
--   This is a building block for the even-$k$ analysis of the process on a path: it feeds the result that $xy\in E(P_n^i)$ whenever $(k-1)^i-(y-x)\in\Sigma_k$, which in the Lean proof plays the role of Proposition 6.6 of Fabian, Morris and Szabó for even $k$ and is used for the bipartite far case of the even upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (Theorem 1.2). Specifically, it is one of the witnesses showing that differences in $S_2$ are edges of $P_n^2$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem path_up_e {k n : ℕ} (hk : 4 ≤ k) {x y : Fin n} {s p q : ℕ} (hs : 1 ≤ s)
    (hpq : p + q + s = k - 1) (he : y.val + q = x.val + s * (k - 1) + p)
    (hroom : x.val + p + (k - 1) < n) : HasKPath (PP k n 1) k x y := by sorry

end EvPath

end Cycbp
