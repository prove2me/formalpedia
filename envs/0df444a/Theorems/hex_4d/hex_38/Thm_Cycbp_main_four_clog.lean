-- Prove2me | Theorems.hex_4d.hex_38.Thm_Cycbp_main_four_clog
-- name    : Cycbp.main_four_clog
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:20:53.550949+00:00
-- url     : https://prove2.me/theorems/4d388371-919b-5bd4-a75c-57c5ecd2dbae
-- title:
--   The formula, with the logarithm as a least exponent
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. For every $n \ge 5$: $M_{C_4}(n)$ is the least natural number $\rho$ with $2n - 4 \le 3^\rho$.
-- source:
--   No published source: this is a new result. Statement 14 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

open SimpleGraph

theorem main_four_clog (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = Nat.clog 3 (2 * n - 4) := by sorry

end Cycbp
