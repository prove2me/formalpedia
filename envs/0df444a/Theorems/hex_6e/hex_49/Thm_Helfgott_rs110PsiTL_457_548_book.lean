-- Prove2me | Theorems.hex_6e.hex_49.Thm_Helfgott_rs110PsiTL_457_548_book
-- name    : Helfgott.rs110PsiTL_457_548_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:58.474552+00:00
-- url     : https://prove2.me/theorems/6e4938e2-13ce-50e5-a3fc-4ac4c854fe73
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 457 ≤ x, x ≤ Real.exp 548].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 457 ≤ x, x ≤ Real.exp 548].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_457_548_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 457 ≤ x → x ≤ Real.exp 548 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
