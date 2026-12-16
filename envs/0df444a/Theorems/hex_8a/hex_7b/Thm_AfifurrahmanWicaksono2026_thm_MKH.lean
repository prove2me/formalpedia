-- Prove2me | Theorems.hex_8a.hex_7b.Thm_AfifurrahmanWicaksono2026_thm_MKH
-- name    : AfifurrahmanWicaksono2026.thm_MKH
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:22.536046+00:00
-- url     : https://prove2.me/theorems/8a7b7047-013f-5412-94e6-636412c95061
-- title:
--   Theorem 1.2: asymptotics of M(K, H)
-- statement:
--   Uniformly for sqrt(H) <= K <= H, M(K, H) = (6K/pi^2) log H (1 - log(K/H)) + O(H); and for every fixed integer a >= 0, M(H - a, H) = (6/pi^2) H log H + omega H + O(H^{2/3}).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Theorem 1.2

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem thm_MKH :
    (∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H K : ℕ, H₀ ≤ H → Real.sqrt H ≤ K → K ≤ H →
      |(M K H : ℝ) - 6 * K / Real.pi ^ 2 * Real.log H * (1 - Real.log ((K : ℝ) / H))|
          ≤ C₀ * H) ∧
    (∀ α : ℕ, ∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      |(M (H - α) H : ℝ) - (6 / Real.pi ^ 2 * H * Real.log H + ω * H)|
          ≤ C₀ * (H : ℝ) ^ ((2 : ℝ) / 3)) := by
  sorry

end AfifurrahmanWicaksono2026
