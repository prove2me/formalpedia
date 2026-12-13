-- Prove2me | Theorems.hex_9a.hex_d3.Thm_Gadjev2026Hardy_integral_log_sq
-- name    : Gadjev2026Hardy.integral_log_sq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:49.554675+00:00
-- url     : https://prove2.me/theorems/9ad3896b-0df6-5650-a6bf-a5b0aa769e63
-- title:
--   integral_1^k ln^2 x / x^(1/p) dx in closed form
-- statement:
--   For p > 1 and k >= 1, integral_1^k ln^2 x / x^(1/p) dx = q k^(1/q)(ln^2 k - 2q ln k + 2q^2) - 2q^3.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Section 4

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem integral_log_sq {p k : ℝ} (hp : 1 < p) (hk : 1 ≤ k) :
    ∫ x in (1 : ℝ)..k, Real.log x ^ 2 / x ^ (1 / p) =
      conjExp p * k ^ (1 / conjExp p) *
        (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) - 2 * conjExp p ^ 3 := by
  sorry

end Gadjev2026Hardy
