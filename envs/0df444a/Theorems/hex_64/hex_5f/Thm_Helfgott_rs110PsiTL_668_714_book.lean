-- Prove2me | Theorems.hex_64.hex_5f.Thm_Helfgott_rs110PsiTL_668_714_book
-- name    : Helfgott.rs110PsiTL_668_714_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:58.508026+00:00
-- url     : https://prove2.me/theorems/645f89ac-7720-54e5-bb45-850ace32d30f
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 668 ≤ x, x ≤ Real.exp 714].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 668 ≤ x, x ≤ Real.exp 714].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_668_714_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 668 ≤ x → x ≤ Real.exp 714 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
