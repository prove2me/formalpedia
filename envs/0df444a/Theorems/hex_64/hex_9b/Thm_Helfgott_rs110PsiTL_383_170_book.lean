-- Prove2me | Theorems.hex_64.hex_9b.Thm_Helfgott_rs110PsiTL_383_170_book
-- name    : Helfgott.rs110PsiTL_383_170_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T12:36:16.304568+00:00
-- url     : https://prove2.me/theorems/649b7de4-a91b-53f5-be23-65bbf2a3ed0e
-- title:
--   Schoenfeld (5.6b*) for e^38.3 <= x <= e^170 under finite RH (Rows38 piece).
-- statement:
--   Schoenfeld (5.6b*) for e^38.3 <= x <= e^170 under finite RH (Rows38 piece).
-- source:
--   RSBounds/Schoenfeld1976Rows23/Rows38/Rows4 (Helfgott arXiv:1501.05438, Schoenfeld 1976 Thm 7*).

import Mathlib

theorem Helfgott.rs110PsiTL_383_170_book :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 38.3 ≤ x → x ≤ Real.exp 170 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by sorry
