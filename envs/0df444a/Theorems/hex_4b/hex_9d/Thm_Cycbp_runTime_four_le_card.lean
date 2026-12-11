-- Prove2me | Theorems.hex_4b.hex_9d.Thm_Cycbp_runTime_four_le_card
-- name    : Cycbp.runTime_four_le_card
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:18:19.35654+00:00
-- url     : https://prove2.me/theorems/4b9d6298-3d87-50dc-b347-16413bc54185
-- title:
--   Every graph on $m$ vertices: $\tau \le \lceil \log_3(2m-4) \rceil$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $G$ be a graph on $m$ vertices. Then $\tau(G) \le \lceil \log_3(2m-4) \rceil$, the least $\rho$ with $2m - 4 \le 3^\rho$. (For $m \le 2$ the bound is $0$.)
-- source:
--   No published source: this is a new result. Statement 7 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

universe u

theorem runTime_four_le_card {V : Type u} [Fintype V] (G : SimpleGraph V) :
    runTime 4 G ≤ Nat.clog 3 (2 * Fintype.card V - 4) := by sorry

end Cycbp
