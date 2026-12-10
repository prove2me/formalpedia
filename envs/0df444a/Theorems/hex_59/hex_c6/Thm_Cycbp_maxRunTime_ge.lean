-- Prove2me | Theorems.hex_59.hex_c6.Thm_Cycbp_maxRunTime_ge
-- name    : Cycbp.maxRunTime_ge
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:01:30.890306+00:00
-- url     : https://prove2.me/theorems/59c6d152-4176-53a3-bdb8-94259616fbad
-- title:
--   Lower bound $M_{C_k}(n) \ge \max(\tfrac{k+1}{2}, r_k(n))$ (proof of Theorem 1.2)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 5$ be odd and $n \ge k$. Then $M_{C_k}(n) \ge \max\bigl(\tfrac{k+1}{2},\, r_k(n)\bigr)$, where $r_k(n)$ is the least natural number $\rho$ with $n + k^2 - 4k + 2 \le (k-1)^\rho$, that is, $r_k(n) = \lceil \log_{k-1}(n + k^2 - 4k + 2) \rceil$.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 6 (Proofs of the main statements), proof of Theorem 1.2 (lower bound).

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

theorem maxRunTime_ge {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    max ((k + 1) / 2) (r n k) ≤ maxRunTime k n := by sorry

end Cycbp
