-- Prove2me | Theorems.hex_87.hex_b4.Thm_LL_DecompF6565_theta_lt_of_le_fifty_million_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_fifty_million_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T21:06:51.458564+00:00
-- url     : https://prove2.me/theorems/87b43d95-c191-5dc6-8d77-e1fc3a09f0f4
-- title:
--   $\theta(x)<x$ for $4\cdot10^7<x\le 5\cdot10^7$
-- statement:
--   For every real number $x$ with $4\cdot10^7<x\le 5\cdot10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 4*10^7 < x <= 5*10^7

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_fifty_million_F6565 (x : ℝ) (hx : 4 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 5 * 10 ^ 7) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
