-- Prove2me | Theorems.hex_d4.hex_3a.Thm_Cycbp_adj_of_odd_path_four
-- name    : Cycbp.adj_of_odd_path_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:17:02.025964+00:00
-- url     : https://prove2.me/theorems/d43a105f-32b8-5fd3-875d-2ecea61110d3
-- title:
--   Odd paths of length at most $3^i$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. In any graph $G$, if $x$ and $y$ are the two ends of a path with $d$ edges, where $d$ is odd and $d \le 3^i$, then $xy$ is an edge of $G_i$.
-- source:
--   No published source: this is a new result. Statement 1 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

theorem adj_of_odd_path_four {V : Type u} {G : SimpleGraph V} {u : ℕ → V} {x y : V} {d i : ℕ}
    (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : d ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by sorry

end Cycbp
