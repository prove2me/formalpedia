-- Prove2me | Theorems.hex_ba.hex_fa.Thm_Gabric2026_thm_main
-- name    : Gabric2026.thm_main
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:45:02.86436+00:00
-- url     : https://prove2.me/theorems/bafa9876-2e20-5422-bf41-c025803930d9
-- title:
--   Theorem 1: log R_k(n) = log k! + Theta((k-1)^(1/3) n^(2/3))
-- statement:
--   There are absolute constants g0, g1 > 0 such that for 2 <= k <= n: g0 (log k! + B) <= log R^all_k(n) <= log R_k(n) <= log k! + g1 B, with B = (k-1)^(1/3) n^(2/3); and if n >= 4(k-1) then log R^all_k(n) >= log k! + g0 B.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Theorem 1

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem thm_main : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ 0 < γ₁ ∧ ∀ k n : ℕ, 2 ≤ k → k ≤ n →
    γ₀ * (Real.log (k.factorial : ℝ) + B k n) ≤ Real.log (Rall k n : ℝ) ∧
    Real.log (Rall k n : ℝ) ≤ Real.log (R k n : ℝ) ∧
    Real.log (R k n : ℝ) ≤ Real.log (k.factorial : ℝ) + γ₁ * B k n ∧
    (4 * (k - 1) ≤ n →
      Real.log (k.factorial : ℝ) + γ₀ * B k n ≤ Real.log (Rall k n : ℝ)) := by
  sorry

end Gabric2026
