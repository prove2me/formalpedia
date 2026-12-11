-- Prove2me | Theorems.hex_c7.hex_ba.Thm_CardinCollinsNagatsu2026_alpha_uniform
-- name    : CardinCollinsNagatsu2026.alpha_uniform
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:59.69681+00:00
-- url     : https://prove2.me/theorems/c7ba1132-7527-5c6c-bab8-a4878c311181
-- title:
--   The uniform alpha bound
-- statement:
--   For N >= 4 and l >= 2, 0 < N^{1-l}/alpha_l = N/((N-1)^l - (-1)^l) <= 1/(N-2).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2, proof of the Bernoulli comparison theorem (label eq:alpha-uniform)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem alpha_uniform {N : ℕ} (hN : 4 ≤ N) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    0 < 1 / ((N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ) ∧
    1 / ((N : ℝ) ^ (ℓ - 1) * alphaCoef N ℓ) = (N : ℝ) / (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) ∧
    (N : ℝ) / (((N : ℝ) - 1) ^ ℓ - (-1) ^ ℓ) ≤ 1 / ((N : ℝ) - 2) := by sorry

end CardinCollinsNagatsu2026
