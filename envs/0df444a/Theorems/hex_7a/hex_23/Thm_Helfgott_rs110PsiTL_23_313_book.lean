-- Prove2me | Theorems.hex_7a.hex_23.Thm_Helfgott_rs110PsiTL_23_313_book
-- name    : Helfgott.rs110PsiTL_23_313_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:54.215672+00:00
-- url     : https://prove2.me/theorems/7a23f6a5-a12f-568a-8a98-8a7501b956e7
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 23 ≤ x, x ≤ Real.exp 313].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 23 ≤ x, x ≤ Real.exp 313].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_23_313_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 23 ≤ x → x ≤ Real.exp 313 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
