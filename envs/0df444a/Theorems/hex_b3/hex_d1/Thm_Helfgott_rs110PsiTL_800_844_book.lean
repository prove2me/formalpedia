-- Prove2me | Theorems.hex_b3.hex_d1.Thm_Helfgott_rs110PsiTL_800_844_book
-- name    : Helfgott.rs110PsiTL_800_844_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:43:00.381331+00:00
-- url     : https://prove2.me/theorems/b3d1e88d-1ac1-5620-bd35-51e56235d07a
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 800 ≤ x, x ≤ Real.exp 844].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 800 ≤ x, x ≤ Real.exp 844].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_800_844_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 800 ≤ x → x ≤ Real.exp 844 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
