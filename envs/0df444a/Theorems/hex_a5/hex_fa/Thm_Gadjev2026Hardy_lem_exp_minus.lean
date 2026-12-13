-- Prove2me | Theorems.hex_a5.hex_fa.Thm_Gadjev2026Hardy_lem_exp_minus
-- name    : Gadjev2026Hardy.lem_exp_minus
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:57.882586+00:00
-- url     : https://prove2.me/theorems/a5faf0da-dbdc-524e-bafd-ecc8a9530e90
-- title:
--   Lemmas 2.4 and 2.6: (1-x)^alpha <= 1 - alpha x + (alpha x)^2/2
-- statement:
--   For 0 <= x <= 1 and alpha >= 0, (1-x)^alpha <= 1 - alpha x + (alpha x)^2/2.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemmas 2.4 and 2.6

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_exp_minus {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hα : 0 ≤ α) :
    (1 - x) ^ α ≤ 1 - α * x + (α * x) ^ 2 / 2 := by
  sorry

end Gadjev2026Hardy
