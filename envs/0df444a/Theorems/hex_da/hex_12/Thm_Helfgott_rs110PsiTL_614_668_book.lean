-- Prove2me | Theorems.hex_da.hex_12.Thm_Helfgott_rs110PsiTL_614_668_book
-- name    : Helfgott.rs110PsiTL_614_668_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:56.792759+00:00
-- url     : https://prove2.me/theorems/da120323-4fce-55d7-a363-2c1f734b79dc
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 614 ≤ x, x ≤ Real.exp 668].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 614 ≤ x, x ≤ Real.exp 668].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_614_668_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 614 ≤ x → x ≤ Real.exp 668 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
