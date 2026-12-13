-- Prove2me | Theorems.hex_59.hex_24.Thm_LL_DecompF6574_theta_lt_of_le_seven_million
-- name    : LL_DecompF6574.theta_lt_of_le_seven_million
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-12T20:55:16.408165+00:00
-- url     : https://prove2.me/theorems/5924ff0b-7eba-598e-9635-ab083685b611
-- title:
--   $\theta(x)<x$ for $4\cdot10^6<x\le 7\cdot10^6$
-- statement:
--   For every real number $x$ with $4\cdot10^6<x\le 7\cdot10^6$, Chebyshev's function $\theta(x)=\sum_{p\le x,\ p\text{ prime}}\log p$ satisfies $\theta(x)<x$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Illinois J. Math. 6, 1962, Theorem 18, range 4*10^6 < x <= 7*10^6

import Mathlib

open Real

namespace LL_DecompF6574
theorem theta_lt_of_le_seven_million (x : ℝ) (hx : 4 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 7 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by sorry
end LL_DecompF6574
