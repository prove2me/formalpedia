-- Prove2me | Theorems.hex_65.hex_c9.Thm_Gadjev2026Hardy_partial_sum_aStar
-- name    : Gadjev2026Hardy.partial_sum_aStar
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:36.630335+00:00
-- url     : https://prove2.me/theorems/65c9bc62-b2de-5df0-bd1b-6281d07fa680
-- title:
--   sum_{j<=k} a*_j = q (k+1)^(1/q) sin(alpha ln(k+1))
-- statement:
--   For p > 1, every alpha and k >= 0, sum_{j=1}^k a*_j = q (k+1)^(1/q) sin(alpha ln(k+1)).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Section 3

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem partial_sum_aStar {p : ℝ} (hp : 1 < p) (α : ℝ) (k : ℕ) :
    ∑ j ∈ Icc 1 k, aStar p α j =
      conjExp p * ((k : ℝ) + 1) ^ (1 / conjExp p) * Real.sin (α * Real.log ((k : ℝ) + 1)) := by
  sorry

end Gadjev2026Hardy
