-- Prove2me | Theorems.hex_62.hex_8f.Thm_Cycbp_EvPath_PP2_of_S2_e
-- name    : Cycbp.EvPath.PP2_of_S2_e
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:46:22.188589+00:00
-- url     : https://prove2.me/theorems/628f6fad-883a-5e40-8ab4-2c68b4ee2e43
-- title:
--   Differences in $S_2$ are edges of $P_n^2$ (for $k\ge 4$)
-- statement:
--   Let $k\ge 4$ and $n\ge 2(k-1)$ be natural numbers. Let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, with edges $\{j,j+1\}$, and let $P_n^i$ denote the graph obtained from $P_n$ after $i$ rounds of the $C_k$-bootstrap process (one round adds every non-edge $xy$, $x\ne y$, whose ends are joined by a path on exactly $k$ vertices of the current graph). Say that a natural number $e$ lies in $S_2$ (`Cycbp.S2 k e`) if $e\ge 1$ and there are natural numbers $s,p,q$ with $p+q+s=k-1$ and $e+q=s(k-1)+p$; equivalently $e=s(k-1)+t$ with $0\le s\le k-1$, $|t|\le k-1-s$ and $t\equiv k-1-s\pmod 2$.
--
--   Let $x,y\in\{0,\dots,n-1\}$ with $x<y$, and suppose $y-x\in S_2$. Then
--
--   $$
--   xy\in E(P_n^2).
--   $$
--
--   No parity assumption on $k$ is made.
--
--   This is a building block for the even-$k$ analysis of the process on a path: it feeds the result that $xy\in E(P_n^i)$ whenever $(k-1)^i-(y-x)\in\Sigma_k$, which in the Lean proof plays the role of Proposition 6.6 of Fabian, Morris and Szabó for even $k$ and is used for the bipartite far case of the even upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (Theorem 1.2). This lemma describes the edges created in the second round, from which the later rounds are built by concatenating blocks.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem PP2_of_S2_e {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * (k - 1) ≤ n)
    {x y : Fin n} (hxy : x.val < y.val) (h : S2 k (y.val - x.val)) : (PP k n 2).Adj x y := by sorry

end EvPath

end Cycbp
