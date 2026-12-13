-- Prove2me | Theorems.hex_a3.hex_67.Thm_Helfgott_rs110PsiTL_920_947_book
-- name    : Helfgott.rs110PsiTL_920_947_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:43:01.596148+00:00
-- url     : https://prove2.me/theorems/a3674a72-c600-5b35-9312-3525c75d45ab
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 920 ≤ x, x ≤ Real.exp 947].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 920 ≤ x, x ≤ Real.exp 947].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_920_947_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 920 ≤ x → x ≤ Real.exp 947 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
