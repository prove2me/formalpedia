-- Prove2me | Theorems.hex_54.hex_32.Thm_Helfgott_target6_book_v2
-- name    : Helfgott.target6_book_v2
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-13T13:34:21.223245+00:00
-- url     : https://prove2.me/theorems/5432a2ee-18a1-5163-8ab2-bb4c5e2b6a61
-- title:
--   Target 6 (unconditional): no Riemann Hypothesis premise
-- statement:
--   Same explicit bound for the reciprocal-Mobius partial sum as target6_book, with the finite-RH premise removed; the psi/theta estimate is supplied by the already proved unconditional rs110PsiThetaLog_book_v2.
-- source:
--   Helfgott.target6_book with finite-RH premise removed

import Mathlib

theorem Helfgott.target6_book_v2 :
(
∀ x : ℝ, Real.exp 22 ≤ x →
|Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
|Chebyshev.theta x - x| < 0.0077629 * x / Real.log x) →
(∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x) →
(∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ)) →
(∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
|∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) →
(∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 →
∑ k ∈ Finset.Icc 2 n, |(ArithmeticFunction.vonMangoldt k : ℝ) - 1| ≤ 2 * ((n : ℝ) - 1)) →
∀ x : ℝ, 11815 ≤ x →
|∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry
