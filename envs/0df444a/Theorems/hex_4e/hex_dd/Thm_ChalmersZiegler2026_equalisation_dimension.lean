-- Prove2me | Theorems.hex_4e.hex_dd.Thm_ChalmersZiegler2026_equalisation_dimension
-- name    : ChalmersZiegler2026.equalisation_dimension
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:30:15.915413+00:00
-- url     : https://prove2.me/theorems/4edd67ea-afd3-5593-9c62-324360702200
-- title:
--   Dimension count of the equalisation step
-- statement:
--   With P = floor(R/S), n = N R^N and d = N P C R^(N-1) d0 + n - (N - 1) P S R^(N-1): d/n = (PS/R)(C d0/S) + 1/N + (1 - 1/N)(R - PS)/R and d/n <= C d0/S + 1/N + S/R, for N >= 1 and 0 < S <= R.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), End of Section 4 (proof of Proposition 2.2)

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem equalisation_dimension (N R S C d₀ : ℕ) (hN : 1 ≤ N) (hS : 0 < S) (hR : S ≤ R) :
    ((N : ℝ) * (R / S : ℕ) * C * (R : ℝ) ^ (N - 1) * d₀ + (N : ℝ) * (R : ℝ) ^ N
        - ((N : ℝ) - 1) * (R / S : ℕ) * S * (R : ℝ) ^ (N - 1)) / ((N : ℝ) * (R : ℝ) ^ N)
      = ((R / S : ℕ) * S / R : ℝ) * (C * d₀ / S) + 1 / N
        + (1 - 1 / (N : ℝ)) * (((R : ℝ) - (R / S : ℕ) * S) / R) ∧
    ((N : ℝ) * (R / S : ℕ) * C * (R : ℝ) ^ (N - 1) * d₀ + (N : ℝ) * (R : ℝ) ^ N
        - ((N : ℝ) - 1) * (R / S : ℕ) * S * (R : ℝ) ^ (N - 1)) / ((N : ℝ) * (R : ℝ) ^ N)
      ≤ C * d₀ / S + 1 / N + S / R := by
  sorry

end ChalmersZiegler2026
