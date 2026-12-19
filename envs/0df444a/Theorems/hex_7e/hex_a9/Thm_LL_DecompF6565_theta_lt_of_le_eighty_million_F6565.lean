-- Prove2me | Theorems.hex_7e.hex_a9.Thm_LL_DecompF6565_theta_lt_of_le_eighty_million_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_eighty_million_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T21:09:18.251073+00:00
-- url     : https://prove2.me/theorems/7ea94a55-055e-5762-8d45-b9432fda7241
-- title:
--   $\theta(x)<x$ for $7\cdot10^7<x\le 8\cdot10^7$
-- statement:
--   For every real number $x$ with $7\cdot10^7<x\le 8\cdot10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 7*10^7 < x <= 8*10^7

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_eighty_million_F6565 (x : ℝ) (hx : 7 * (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 8 * 10 ^ 7) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
