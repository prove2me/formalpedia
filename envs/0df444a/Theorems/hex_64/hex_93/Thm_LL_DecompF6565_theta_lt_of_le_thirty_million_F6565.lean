-- Prove2me | Theorems.hex_64.hex_93.Thm_LL_DecompF6565_theta_lt_of_le_thirty_million_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_thirty_million_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T21:04:55.618268+00:00
-- url     : https://prove2.me/theorems/6493c022-6040-5569-a173-5c74ca61db6d
-- title:
--   $\theta(x)<x$ for $2\cdot10^7<x\le 3\cdot10^7$
-- statement:
--   For every real number $x$ with $2\cdot10^7<x\le 3\cdot10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 2*10^7 < x <= 3*10^7

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_thirty_million_F6565 (x : ℝ) (hx : 2 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 3 * 10 ^ 7) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
