-- Prove2me | Theorems.hex_9a.hex_d6.Thm_Cycbp_exists_odd_walk_of_proc_adj
-- name    : Cycbp.exists_odd_walk_of_proc_adj
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:17:09.959009+00:00
-- url     : https://prove2.me/theorems/9ad6bef4-e78a-5be7-9524-f5d203eee17b
-- title:
--   The process joins only pairs at odd walk distance
-- statement:
--   Let $k$ be even, $G$ a graph, and $G_i$ the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge). If $xy$ is an edge of $G_i$, then $G$ contains a walk from $x$ to $y$ with an odd number of edges.
-- source:
--   No published source: this is a new result. Statement 2 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem exists_odd_walk_of_proc_adj {V : Type u} {k : ℕ} (heven : Even k) (G : SimpleGraph V)
    (i : ℕ) (x y : V) (h : (proc k G i).Adj x y) : ∃ w : G.Walk x y, Odd w.length := by sorry

end Cycbp
