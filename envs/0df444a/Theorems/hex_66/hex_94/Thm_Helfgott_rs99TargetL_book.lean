-- Prove2me | Theorems.hex_66.hex_94.Thm_Helfgott_rs99TargetL_book
-- name    : Helfgott.rs99TargetL_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T13:37:07.512462+00:00
-- url     : https://prove2.me/theorems/66948566-ed9f-5671-a1da-4e28612861c9
-- statement:
--   Moebius003 TargetL: from Schoenfeld PsiThetaLog (S), PsiCert (P), MertensSqrt (M), SmallMoebiusSum (m) and FiniteRH 1894438.5122, deduce |sum_{n<=x} mu(n)/n| <= 0.03/log x for x >= 11815, with the von Mangoldt input (L) discharged internally.
-- source:
--   RSBounds/Moebius003/TargetL.lean::target_L

import Mathlib

theorem Helfgott.rs99TargetL_book :
    ((∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
        |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x) →
    (∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x) →
    (∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
      10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ)) →
    (∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
      |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) →
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
    ∀ x : ℝ, 11815 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry
