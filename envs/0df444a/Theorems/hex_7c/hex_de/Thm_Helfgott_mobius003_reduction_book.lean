-- Prove2me | Theorems.hex_7c.hex_de.Thm_Helfgott_mobius003_reduction_book
-- name    : Helfgott.mobius003_reduction_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T07:09:39.352341+00:00
-- url     : https://prove2.me/theorems/7cded075-fb4f-5516-a99f-0b1d2bcbee1e
-- title:
--   mobius003 reduction: (S)+(P)+(M)+(m)+(RH) imply the Ramare-Mobius bound
-- statement:
--   Assume (S) the Schoenfeld 1976 Theorem 7* estimate for psi and theta under the finite Riemann hypothesis; (P) |psi(x)-x| <= (4/5)sqrt(x) on [1500, 10^10]; (M) the Mertens square-root bound |M(n)| <= 0.571 sqrt(n) for 33 <= n <= 10^9; (m) |sum_{k<=n} mu(k)/k| log(n+1) <= 0.03 for 11815 <= n <= 6*10^5; and (RH) the Riemann hypothesis below height 1894438.5122. Then for every real x >= 11815, |sum_{n<=x} mu(n)/n| <= 0.03 / log x. This is the reduction step of Helfgott's note mobius003.tex, kept apart from its five explicit inputs.
-- source:
--   https://github.com/Garald1/RSBounds (RSBounds/...: theorem target_L in the Moebius003 module; note mobius003.tex)

import Mathlib

theorem Helfgott.mobius003_reduction_book :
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
