-- Prove2me | Theorems.hex_54.hex_e5.Thm_Cycbp_main
-- name    : Cycbp.main
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:01:38.390415+00:00
-- url     : https://prove2.me/theorems/54e5bfd0-f882-53e3-95b0-d474f555a52b
-- title:
--   Maximum running time of the $C_k$-process for odd $k$, integer-logarithm form (Theorem 1.2)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 5$ be odd and $n \ge k$. Then $M_{C_k}(n) = \max\bigl(\tfrac{k+1}{2},\, r_k(n)\bigr)$, where $r_k(n)$ is the least natural number $\rho$ with $n + k^2 - 4k + 2 \le (k-1)^\rho$. This is Theorem 1.2 with $\lceil \log_{k-1}(n + k^2 - 4k + 2) \rceil$ written as an integer logarithm.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 1 (Introduction), Theorem 1.2, with $r_k(n)$ as defined after Theorem 1.1.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

namespace Cycbp

theorem main (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max ((k + 1) / 2) (r n k) := by sorry

end Cycbp
