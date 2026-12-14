-- Prove2me | Theorems.hex_91.hex_ba.Thm_Moshchevitin2026_theorem_2_i
-- name    : Moshchevitin2026.theorem_2_i
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:34.072991+00:00
-- url     : https://prove2.me/theorems/91ba2736-ba4f-5c91-8c6b-017d7f6e92ca
-- title:
--   Theorem 2 (i): 1, alpha_1, alpha_2, eta'_1, eta'_2 are linearly independent over the rationals
-- statement:
--   For an even integer b >= 2, the five numbers 1, alpha_1, alpha_2, eta'_1, eta'_2 are linearly independent over the rationals.
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Theorem 2 (i)

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib

namespace Moshchevitin2026

theorem theorem_2_i (b : ℕ) (hb : 2 ≤ b) (he : Even b) (k₀ k₁ k₂ k₃ k₄ : ℤ)
    (h : (k₀ : ℝ) + k₁ * alpha1 b + k₂ * alpha2 b + k₃ * eta1' b + k₄ * eta2' b = 0) :
    k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0 ∧ k₄ = 0 := by
  sorry

end Moshchevitin2026
