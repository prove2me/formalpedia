-- Prove2me | Theorems.hex_98.hex_11.Thm_Helfgott_rs110PsiTL_313_457_book
-- name    : Helfgott.rs110PsiTL_313_457_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:55.199677+00:00
-- url     : https://prove2.me/theorems/98118203-3d17-5024-9206-417f3b24dcf0
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 313 ≤ x, x ≤ Real.exp 457].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 313 ≤ x, x ≤ Real.exp 457].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_313_457_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 313 ≤ x → x ≤ Real.exp 457 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
