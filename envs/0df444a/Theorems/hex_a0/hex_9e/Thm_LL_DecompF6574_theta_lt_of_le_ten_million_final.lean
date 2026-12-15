-- Prove2me | Theorems.hex_a0.hex_9e.Thm_LL_DecompF6574_theta_lt_of_le_ten_million_final
-- name    : LL_DecompF6574.theta_lt_of_le_ten_million_final
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-12T20:57:08.511459+00:00
-- url     : https://prove2.me/theorems/a09ef120-37ad-5e35-a19c-34e75915cb5d
-- title:
--   $\theta(x)<x$ for $7\cdot10^6<x\le 10^7$
-- statement:
--   For every real number $x$ with $7\cdot10^6<x\le 10^7$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 7*10^6 < x <= 10^7

import Mathlib

open Real

namespace LL_DecompF6574
theorem theta_lt_of_le_ten_million_final (x : ℝ) (hx : 7 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by sorry
end LL_DecompF6574
