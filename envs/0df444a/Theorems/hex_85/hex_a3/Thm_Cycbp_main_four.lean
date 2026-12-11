-- Prove2me | Theorems.hex_85.hex_a3.Thm_Cycbp_main_four
-- name    : Cycbp.main_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:20:41.61948+00:00
-- url     : https://prove2.me/theorems/85a35a78-bd52-5fe9-88fa-59dc6c2fe785
-- title:
--   The formula, in the form of the even-$k$ formula
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. For every $n \ge 5$: $M_{C_4}(n) = r(n,4)$, where $r(n,k)$ is the least natural number $\rho$ with $2n + k^2 - 5k \le (k-1)^\rho$, that is $\lceil \log_{k-1}(2n + k^2 - 5k) \rceil$.
-- source:
--   No published source: this is a new result. Statement 13 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem main_four (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = rE n 4 := by sorry

end Cycbp
