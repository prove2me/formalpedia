-- Prove2me | Theorems.hex_60.hex_2f.Thm_LL_DecompF6575_leaf_theta_nat_lt_F6575
-- name    : LL_DecompF6575.leaf_theta_nat_lt_F6575
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-07T11:37:49.396555+00:00
-- url     : https://prove2.me/theorems/602f7a42-c74f-5f35-80c7-f7ba7c5fa858
-- title:
--   $\theta(n)<n$ for $1000\le n\le 10^4$
-- statement:
--   For every natural number $n$ with $1000\le n\le 10^4$, Chebyshev's function $\theta(n)=\sum_{p\le n,\ p\text{ prime}}\log p$ satisfies $\theta(n)<n$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 1000 < x <= 10^4

import Mathlib

open Real

namespace LL_DecompF6575
theorem leaf_theta_nat_lt_F6575 (n : ℕ) (h1 : (1000 : ℝ) ≤ (n : ℝ)) (h2 : (n : ℝ) ≤ 10 ^ 4) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by sorry
end LL_DecompF6575
