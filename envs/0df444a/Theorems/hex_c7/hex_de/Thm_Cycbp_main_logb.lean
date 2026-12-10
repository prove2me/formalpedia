-- Prove2me | Theorems.hex_c7.hex_de.Thm_Cycbp_main_logb
-- name    : Cycbp.main_logb
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:01:48.194076+00:00
-- url     : https://prove2.me/theorems/c7ded41b-efc3-5ec4-b2aa-914106ea8856
-- title:
--   Maximum running time of the $C_k$-bootstrap process for odd $k \ge 5$ and every $n \ge k$ (Theorem 1.2)
-- statement:
--   Notation: $G_i$ is the graph after $i$ rounds of the $C_k$-process started at $G$ (in each round, every non-adjacent pair joined by a path on $k$ vertices becomes an edge), $\tau(G)$ is the first $i$ with $G_i = G_{i+1}$, and $M_{C_k}(n)$ is the maximum of $\tau(G)$ over graphs on $n$ vertices. Let $k \ge 5$ be odd and $n \ge k$. Then $$M_{C_k}(n) = \max\Bigl(\tfrac{k+1}{2},\ \bigl\lceil \log_{k-1}(n + k^2 - 4k + 2) \bigr\rceil\Bigr).$$ The logarithm is the real logarithm to base $k-1$ and the ceiling is taken in the natural numbers. The paper's theorem also states $M_{C_k}(n) = 0$ for $n < k$; that clause is a separate item of this mission.
-- source:
--   A. J. Lizardi, "The maximum running time of the $C_k$-bootstrap process for odd $k$, for every $n$" (November 2026), https://github.com/alejlizardi/ck-bootstrap-running-time (PDF: https://github.com/alejlizardi/ck-bootstrap-running-time/blob/main/paper/ck_running_time.pdf), Section 1 (Introduction), Theorem 1.2.

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

theorem main_logb (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n =
      max ((k + 1) / 2) ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2)⌉₊ := by sorry

end Cycbp
