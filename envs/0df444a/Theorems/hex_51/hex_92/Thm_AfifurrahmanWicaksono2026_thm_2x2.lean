-- Prove2me | Theorems.hex_51.hex_92.Thm_AfifurrahmanWicaksono2026_thm_2x2
-- name    : AfifurrahmanWicaksono2026.thm_2x2
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:08.6924+00:00
-- url     : https://prove2.me/theorems/5192fe1a-3e31-56df-9c6c-3fc60fff649e
-- title:
--   Theorem 1.1: asymptotic count of nondiagonalizable 2 x 2 integer matrices
-- statement:
--   N_2(H) and R_2(H) both equal (36/pi^2) H^2 log H + omega_0 H^2 + O(H^{5/3} (log H)^{2/3}) as H -> infinity.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Theorem 1.1

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem thm_2x2 :
    ∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      |(N 2 H : ℝ) - (36 / Real.pi ^ 2 * (H : ℝ) ^ 2 * Real.log H + ω₀ * (H : ℝ) ^ 2)|
          ≤ C₀ * (H : ℝ) ^ ((5 : ℝ) / 3) * Real.log H ^ ((2 : ℝ) / 3) ∧
      |(R 2 H : ℝ) - (36 / Real.pi ^ 2 * (H : ℝ) ^ 2 * Real.log H + ω₀ * (H : ℝ) ^ 2)|
          ≤ C₀ * (H : ℝ) ^ ((5 : ℝ) / 3) * Real.log H ^ ((2 : ℝ) / 3) := by
  sorry

end AfifurrahmanWicaksono2026
