-- Prove2me | Theorems.hex_ca.hex_d8.Thm_Cycbp_exists_rE_le_runTime_even
-- name    : Cycbp.exists_rE_le_runTime_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:08:39.913515+00:00
-- url     : https://prove2.me/theorems/cad8f968-147c-5b49-9da7-2cfc17ccd31f
-- title:
--   The logarithmic lower bound, for $r(n,k) \ge 5$
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Here $r(n,k)$ is the least natural number $\rho$ with $2n + k^2 - 5k \le (k-1)^{\rho}$, that is $\lceil \log_{k-1}(2n + k^2 - 5k) \rceil$. Let $k \ge 6$ be even, $n \ge k$, and suppose $r(n,k) \ge 5$. Then there is a graph $G$ on $n$ vertices with $\tau(G) \ge r(n,k)$. (The hypothesis $n \ge k$ is implied by $r(n,k) \ge 5$.)
-- source:
--   No published source: this is a new result. Statement 5 of the mission description. The statement and a natural-language proof were produced by AI agents (Claude models) in December 2026 and formalized in Lean 4 directly afterwards; the natural-language proof has not been refereed. Related: D. Fabian, P. Morris, T. Szabó, Slow graph bootstrap percolation I: Cycles, https://arxiv.org/abs/2308.00498, Theorem 1.2 (the case of even k for large n).

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE

namespace Cycbp

open SimpleGraph

theorem exists_rE_le_runTime_even {k n : ℕ} (hk : 6 ≤ k) (heven : Even k) (hn : k ≤ n)
    (hr : 5 ≤ rE n k) : ∃ G : SimpleGraph (Fin n), rE n k ≤ runTime k G := by sorry

end Cycbp
