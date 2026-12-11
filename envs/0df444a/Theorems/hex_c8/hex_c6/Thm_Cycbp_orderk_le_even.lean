-- Prove2me | Theorems.hex_c8.hex_c6.Thm_Cycbp_orderk_le_even
-- name    : Cycbp.orderk_le_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:08:23.191191+00:00
-- url     : https://prove2.me/theorems/c8c6772d-3ff7-5579-9c95-8a61c9abc04d
-- title:
--   Graphs on exactly $k$ vertices
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 6$ be even and $G$ a graph on exactly $k$ vertices. Then $\tau(G) \le k/2 + 1$. (Connectivity is not assumed.)
-- source:
--   No published source: this is a new result. Statement 3 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem orderk_le_even {V : Type u} [Fintype V] (hk6 : 6 ≤ k) (hke : k % 2 = 0) (G : SimpleGraph V)
    (hV : Fintype.card V = k) : runTime k G ≤ k / 2 + 1 := by sorry

end Cycbp
