-- Prove2me | Theorems.hex_6e.hex_91.Thm_Cycbp_EvPath_block_small_e
-- name    : Cycbp.EvPath.block_small_e
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:46:43.532428+00:00
-- url     : https://prove2.me/theorems/6e91da5d-cfa3-513d-8eff-60a2bac4696d
-- title:
--   Small odd differences are edges of $P_n^i$ (even $k$)
-- statement:
--   Let $k\ge 4$ be even and $n\ge 2(k-1)$. Let $P_n$ be the path graph on the vertices $0,1,\dots,n-1$, with edges $\{j,j+1\}$, and let $P_n^i$ denote the graph obtained from $P_n$ after $i$ rounds of the $C_k$-bootstrap process (one round adds every non-edge $xy$, $x\ne y$, whose ends are joined by a path on exactly $k$ vertices of the current graph).
--
--   Then for every $i\ge 2$ and all $x,y\in\{0,\dots,n-1\}$ with $x<y$ such that $y-x$ is odd and
--
--   $$
--   y-x\le \bigl(2(k-1)+1\bigr)(k-1)^{i-2},
--   $$
--
--   the pair $xy$ is an edge of $P_n^i$.
--
--   This is a building block for the even-$k$ analysis of the process on a path: it feeds the result that $xy\in E(P_n^i)$ whenever $(k-1)^i-(y-x)\in\Sigma_k$, which in the Lean proof plays the role of Proposition 6.6 of Fabian, Morris and Szabó for even $k$ and is used for the bipartite far case of the even upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (Theorem 1.2). This lemma takes care of the pairs at small odd distance, the case in which the general argument for odd $k$ had to be replaced.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

namespace EvPath

theorem block_small_e {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (hn : 2 * (k - 1) ≤ n) :
    ∀ i, 2 ≤ i → ∀ (x y : Fin n), x.val < y.val → (y.val - x.val) % 2 = 1 →
      y.val - x.val ≤ (2 * (k - 1) + 1) * (k - 1) ^ (i - 2) → (PP k n i).Adj x y := by sorry

end EvPath

end Cycbp
