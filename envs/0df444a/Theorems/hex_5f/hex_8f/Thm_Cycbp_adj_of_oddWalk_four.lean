-- Prove2me | Theorems.hex_5f.hex_8f.Thm_Cycbp_adj_of_oddWalk_four
-- name    : Cycbp.adj_of_oddWalk_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:17:59.299414+00:00
-- url     : https://prove2.me/theorems/5f8f85f2-3957-53c1-828a-527ff076b2a6
-- title:
--   Pairs joined by an odd walk are adjacent by round $\lceil \log_3(2m-4) \rceil$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $G$ be a graph on $m$ vertices and $x \ne y$ two vertices joined by a walk with an odd number of edges. Then $xy$ is an edge of $G_i$ for every $i$ with $2m - 4 \le 3^i$.
-- source:
--   No published source: this is a new result. Statement 5 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem adj_of_oddWalk_four {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (w : G.Walk x y) (hw : Odd w.length) (i : ℕ) (hi : 2 * Fintype.card V - 4 ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by sorry

end Cycbp
