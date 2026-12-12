-- Prove2me | Theorems.hex_7d.hex_8c.Thm_Helfgott_sum_vonMangoldt_nonprime_lt_book
-- name    : Helfgott.sum_vonMangoldt_nonprime_lt_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T03:28:15.786621+00:00
-- url     : https://prove2.me/theorems/7d8c163f-7cbe-5565-b3c6-87508bc4186d
-- title:
--   Helfgott.sum_vonMangoldt_nonprime_lt_book
-- statement:
--   For every real y > 0, the sum of the von Mangoldt function Λ over the integers n with 1 ≤ n ≤ ⌊y⌋ that are NOT prime is less than 1.4262·√y. This is the quantitative form of Λ = μ * log = 1* · log - θ, i.e. of ψ(y) − θ(y) < 1.4262 √y [RS62, Thm. 13], and is the only place where the explicit bound for ψ enters the Type II decomposition.

import Mathlib
open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt)

namespace Helfgott

/-- **[RS62, Thm. 13] / [H, (5.5)]**: the von Mangoldt sum over the non-primes (i.e. `ψ(y) − θ(y)`)
is `< 1.4262 √y`. -/
theorem sum_vonMangoldt_nonprime_lt_book {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (vonMangoldt n : ℝ)) < 1.4262 * √y := by sorry

end Helfgott
