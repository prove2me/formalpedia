-- Prove2me | Theorems.hex_b8.hex_ca.Thm_LL_DecompF6565_theta_lt_of_le_twenty_million_F6565
-- name    : LL_DecompF6565.theta_lt_of_le_twenty_million_F6565
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-18T21:03:44.604479+00:00
-- url     : https://prove2.me/theorems/b8ca7c37-fbc6-5b04-84d4-66c94a807557
-- title:
--   $\theta(x)<x$ for $10^7<x\le 2\cdot10^7$
-- statement:
--   For every real number $x$ with $10^7<x\le 2\cdot10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 10^7 < x <= 2*10^7

import Mathlib

open Real

namespace LL_DecompF6565
theorem theta_lt_of_le_twenty_million_F6565 (x : ℝ) (hx : (10 : ℝ) ^ 7 < x)
    (hx' : x ≤ 2 * 10 ^ 7) : Chebyshev.theta x < x := by sorry
end LL_DecompF6565
