-- Prove2me | Theorems.hex_74.hex_b2.Thm_AfifurrahmanWicaksono2026_cor_SL
-- name    : AfifurrahmanWicaksono2026.cor_SL
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:15:28.036306+00:00
-- url     : https://prove2.me/theorems/74b2e5ea-9308-544d-853e-121e17990abe
-- title:
--   Corollary 1.5: nondiagonalizable matrices in SL_2(Z) and SL_3(Z)
-- statement:
--   R^SL_2(H) = (48/pi^2) H log H + 2 omega_1 H + O(H^{2/3}) and R^SL_3(H) = O(H^3 (log H)^6).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Corollary 1.5

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem cor_SL :
    (∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      |(RSL 2 H : ℝ) - (48 / Real.pi ^ 2 * H * Real.log H + 2 * ω₁ * H)|
          ≤ C₀ * (H : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      (RSL 3 H : ℝ) ≤ C₀ * (H : ℝ) ^ 3 * Real.log H ^ 6) := by
  sorry

end AfifurrahmanWicaksono2026
