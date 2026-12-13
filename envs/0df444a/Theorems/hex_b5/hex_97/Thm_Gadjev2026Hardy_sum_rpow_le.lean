-- Prove2me | Theorems.hex_b5.hex_97.Thm_Gadjev2026Hardy_sum_rpow_le
-- name    : Gadjev2026Hardy.sum_rpow_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:59.567333+00:00
-- url     : https://prove2.me/theorems/b5972e25-b2db-5d7c-98cb-beb7c8495276
-- title:
--   Eq. (4.1): sum_{j<=k} j^(-1/p) <= q k^(1/q) - q + 1
-- statement:
--   For p > 1 and k >= 1, sum_{j=1}^k j^(-1/p) <= q k^(1/q) - q + 1.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Eq. (4.1)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem sum_rpow_le {p : ℝ} (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Icc 1 k, ((j : ℝ) ^ (1 / p))⁻¹ ≤
      conjExp p * (k : ℝ) ^ (1 / conjExp p) - conjExp p + 1 := by
  sorry

end Gadjev2026Hardy
