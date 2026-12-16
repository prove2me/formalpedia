-- Prove2me | Theorems.hex_68.hex_3b.Thm_AfifurrahmanWicaksono2026_cor_p
-- name    : AfifurrahmanWicaksono2026.cor_p
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:15:39.586271+00:00
-- url     : https://prove2.me/theorems/683b2199-c61e-5f59-937c-cd5f08e83401
-- title:
--   Corollary 1.6: sums of the restricted divisor function
-- statement:
--   Uniformly for sqrt(H) <= K <= H, sum_{n <= K} tau_H(n^2) = (6K/pi^2) log H (1 - log(K/H)) + O(H); for fixed a > 0, sum_{n <= H - a} tau_H(n^2) = (6/pi^2) H log H + omega H + O(H^{2/3}); and sum_{n <= H} n tau_H(n^2) = (3/(2 pi^2)) H^2 log H + eta H^2 + O(H^{5/3} (log H)^{2/3}).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Corollary 1.6

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem cor_p :
    (∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H K : ℕ, H₀ ≤ H → Real.sqrt H ≤ K → K ≤ H →
      |((∑ n ∈ Finset.Icc 1 K, tauH H (n ^ 2) : ℕ) : ℝ)
          - 6 * K / Real.pi ^ 2 * Real.log H * (1 - Real.log ((K : ℝ) / H))| ≤ C₀ * H) ∧
    (∀ α : ℕ, 0 < α → ∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      |((∑ n ∈ Finset.Icc 1 (H - α), tauH H (n ^ 2) : ℕ) : ℝ)
          - (6 / Real.pi ^ 2 * H * Real.log H + ω * H)| ≤ C₀ * (H : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∃ C₀ : ℝ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      |((∑ n ∈ Finset.Icc 1 H, n * tauH H (n ^ 2) : ℕ) : ℝ)
          - (3 / (2 * Real.pi ^ 2) * (H : ℝ) ^ 2 * Real.log H + η * (H : ℝ) ^ 2)|
          ≤ C₀ * (H : ℝ) ^ ((5 : ℝ) / 3) * Real.log H ^ ((2 : ℝ) / 3)) := by
  sorry

end AfifurrahmanWicaksono2026
