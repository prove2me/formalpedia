-- Prove2me | Theorems.hex_ac.hex_56.Thm_Cycbp_lower_four
-- name    : Cycbp.lower_four
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:19:34.662892+00:00
-- url     : https://prove2.me/theorems/ac560db6-a6bd-5d10-b14b-0fcb3e0eeeea
-- title:
--   Lower bound: a graph with $\tau \ge \lceil \log_3(2n-4) \rceil$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_4$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $4$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_4}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. For every $n \ge 5$ there is a graph $G$ on $n$ vertices with $\tau(G) \ge \lceil \log_3(2n-4) \rceil$.
-- source:
--   No published source: this is a new result. Statement 11 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case k = 4 for large n).

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem lower_four (n : ℕ) (hn : 5 ≤ n) : ∃ G : SimpleGraph (Fin n), rE n 4 ≤ runTime 4 G := by sorry

end Cycbp
