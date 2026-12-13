-- Prove2me | Theorems.hex_5a.hex_75.Thm_Helfgott_rs110PsiTL_22_23_book
-- name    : Helfgott.rs110PsiTL_22_23_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:54.477424+00:00
-- url     : https://prove2.me/theorems/5a755956-da72-511f-8894-91dca9251455
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 22 ≤ x, x ≤ Real.exp 23].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 22 ≤ x, x ≤ Real.exp 23].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_22_23_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x → x ≤ Real.exp 23 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
