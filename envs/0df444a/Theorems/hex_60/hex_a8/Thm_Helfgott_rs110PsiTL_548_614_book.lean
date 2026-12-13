-- Prove2me | Theorems.hex_60.hex_a8.Thm_Helfgott_rs110PsiTL_548_614_book
-- name    : Helfgott.rs110PsiTL_548_614_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T11:42:56.716787+00:00
-- url     : https://prove2.me/theorems/60a84686-df4d-534c-9ad3-aeaf3225d93b
-- title:
--   Schoenfeld (5.6b*) on interval [Real.exp 548 ≤ x, x ≤ Real.exp 614].
-- statement:
--   Schoenfeld (5.6b*) on interval [Real.exp 548 ≤ x, x ≤ Real.exp 614].
-- source:
--   RSBounds/Schoenfeld1976Rows22/Rows38/Rows6/Rows4/Rows2/Large

import Mathlib

import Mathlib

theorem Helfgott.rs110PsiTL_548_614_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 548 ≤ x → x ≤ Real.exp 614 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
