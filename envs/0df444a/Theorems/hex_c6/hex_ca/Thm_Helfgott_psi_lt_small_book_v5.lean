-- Prove2me | Theorems.hex_c6.hex_ca.Thm_Helfgott_psi_lt_small_book_v5
-- name    : Helfgott.psi_lt_small_book_v5
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T03:29:15.28361+00:00
-- url     : https://prove2.me/theorems/c6caa28e-6c56-54c6-87b9-1ffcab1f19ea
-- title:
--   Chebyshev psi upper bound for n <= 10^17
-- statement:
--   For natural numbers n with 1 <= n <= 10^17, psi(n) = sum_{m<=n} Lambda(m) < 1.03883 n. Medium-range explicit Chebyshev bound from the kernel-checked table for n <= 700 and the two-sided explicit-formula estimate |psi(n) - n| <= cW8(n) sqrt(n).
-- source:
--   calr3/ternary-goldbach Prelim/LambdaMu.lean psi_lt_small_prime.

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem psi_lt_small_book_v5 {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 10 ^ 17) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) < 1.03883 * n := by sorry

end Helfgott
