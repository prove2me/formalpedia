-- Prove2me | Theorems.hex_67.hex_38.Thm_Helfgott_rs110PsiThetaLog_22_313_book
-- name    : Helfgott.rs110PsiThetaLog_22_313_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T09:59:06.163175+00:00
-- url     : https://prove2.me/theorems/673885dd-fd3e-5cfa-8573-db4b4f0474b7
-- title:
--   Schoenfeld 1976 (5.6b*) for e^22 <= x <= e^313 under finite RH through 1894438.5122 (Rows22 chain).
-- statement:
--   Schoenfeld 1976 (5.6b*) for e^22 <= x <= e^313 under finite RH through 1894438.5122 (Rows22 chain).
-- source:
--   RSBounds/Schoenfeld1976PsiThetaLog.lean::psiThetaLog and Schoenfeld1976Rows22/Rows6/Rows4 (Helfgott arXiv:1501.05438, Schoenfeld 1976 Thm 7* (5.6b*)).

import Mathlib

theorem Helfgott.rs110PsiThetaLog_22_313_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 22 ≤ x → x ≤ Real.exp 313 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
