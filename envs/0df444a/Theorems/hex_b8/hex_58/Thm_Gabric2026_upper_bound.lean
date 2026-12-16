-- Prove2me | Theorems.hex_b8.hex_58.Thm_Gabric2026_upper_bound
-- name    : Gabric2026.upper_bound
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:47:47.850196+00:00
-- url     : https://prove2.me/theorems/b8580a14-7fdb-5f9d-b036-192e83dde9f4
-- title:
--   Equation (6): R_k(n) <= k! exp(g1 B_k(n))
-- statement:
--   There is g1 > 0 with R_k(n) <= k! exp(g1 (k-1)^(1/3) n^(2/3)) for all 2 <= k <= n.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 5.3, equation (6)

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem upper_bound : ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ k n : ℕ, 2 ≤ k → k ≤ n →
    (R k n : ℝ) ≤ (k.factorial : ℝ) * Real.exp (γ₁ * B k n) := by
  sorry

end Gabric2026
