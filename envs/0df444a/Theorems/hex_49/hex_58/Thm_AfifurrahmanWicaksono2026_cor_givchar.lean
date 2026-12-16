-- Prove2me | Theorems.hex_49.hex_58.Thm_AfifurrahmanWicaksono2026_cor_givchar
-- name    : AfifurrahmanWicaksono2026.cor_givchar
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:47.747585+00:00
-- url     : https://prove2.me/theorems/49587dd1-1fa3-580c-9d4f-6b6ade0e9e1f
-- title:
--   Corollary 1.3: matrices with characteristic polynomial (x - a)^2
-- statement:
--   For fixed a in Z, C_2(H; (x - a)^2) = (24/pi^2) H log H + omega_1 H + O(H^{2/3}).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Corollary 1.3

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem cor_givchar (α : ℤ) :
    ∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      |(C2 H α : ℝ) - (24 / Real.pi ^ 2 * H * Real.log H + ω₁ * H)|
          ≤ C₀ * (H : ℝ) ^ ((2 : ℝ) / 3) := by
  sorry

end AfifurrahmanWicaksono2026
