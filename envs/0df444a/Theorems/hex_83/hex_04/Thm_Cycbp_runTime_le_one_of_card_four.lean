-- Prove2me | Theorems.hex_83.hex_04.Thm_Cycbp_runTime_le_one_of_card_four
-- name    : Cycbp.runTime_le_one_of_card_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:19:18.801217+00:00
-- url     : https://prove2.me/theorems/83043920-95c7-5e6d-8e80-3f3149acf132
-- title:
--   Graphs on $4$ vertices: $\tau \le 1$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Every graph $G$ on exactly $4$ vertices has $\tau(G) \le 1$.
-- source:
--   No published source: this is a new result. Statement 9 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem runTime_le_one_of_card_four {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 4) : runTime 4 G ≤ 1 := by sorry

end Cycbp
