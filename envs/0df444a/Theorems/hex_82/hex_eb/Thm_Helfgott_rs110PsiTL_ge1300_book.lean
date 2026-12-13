-- Prove2me | Theorems.hex_82.hex_eb.Thm_Helfgott_rs110PsiTL_ge1300_book
-- name    : Helfgott.rs110PsiTL_ge1300_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:43:04.088493+00:00
-- url     : https://prove2.me/theorems/82eb3486-dca7-5c0b-a530-cae76ebafe83
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 1300 ≤ x, ∞].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 1300 ≤ x, ∞].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_ge1300_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 1300 ≤ x →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
