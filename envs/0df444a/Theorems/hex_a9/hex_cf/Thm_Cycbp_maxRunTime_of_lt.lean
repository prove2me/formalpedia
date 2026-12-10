-- Prove2me | Theorems.hex_a9.hex_cf.Thm_Cycbp_maxRunTime_of_lt
-- name    : Cycbp.maxRunTime_of_lt
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:00:16.965166+00:00
-- url     : https://prove2.me/theorems/a9cffcf9-b83e-50c9-9d96-f3dea11e9939
-- title:
--   $M_{C_k}(n) = 0$ for $n < k$ (Theorem 1.2, second assertion)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. For all natural numbers $n < k$, $M_{C_k}(n) = 0$. The paper states this for odd $k \ge 5$; here no parity or size condition on $k$ is assumed.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 1, Theorem 1.2 (last clause); also Section 2, Lemma 2.2.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

theorem maxRunTime_of_lt {k n : ℕ} (hnk : n < k) : maxRunTime k n = 0 := by sorry

end Cycbp
