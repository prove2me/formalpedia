-- Prove2me | Theorems.hex_65.hex_9f.Thm_Helfgott_rs110PsiTL_947_1300_book
-- name    : Helfgott.rs110PsiTL_947_1300_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:43:01.806204+00:00
-- url     : https://prove2.me/theorems/659f7369-46a3-50a5-ba67-16e054c73627
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 947 ≤ x, x ≤ Real.exp 1300].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 947 ≤ x, x ≤ Real.exp 1300].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_947_1300_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 947 ≤ x → x ≤ Real.exp 1300 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
