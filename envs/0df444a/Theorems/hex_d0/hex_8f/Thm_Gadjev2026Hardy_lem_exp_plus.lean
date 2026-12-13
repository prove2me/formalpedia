-- Prove2me | Theorems.hex_d0.hex_8f.Thm_Gadjev2026Hardy_lem_exp_plus
-- name    : Gadjev2026Hardy.lem_exp_plus
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:03:19.201603+00:00
-- url     : https://prove2.me/theorems/d08f1291-45ec-58e6-9e60-d970cb9ccbd0
-- title:
--   Lemmas 2.4 and 2.6: (1+x)^alpha <= 1 + alpha x + (alpha x)^2 when alpha x < 1
-- statement:
--   For x >= 0, alpha >= 0 and alpha x < 1, (1+x)^alpha <= 1 + alpha x + (alpha x)^2.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Lemmas 2.4 and 2.6

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_exp_plus {x α : ℝ} (hx : 0 ≤ x) (hα : 0 ≤ α) (h : α * x < 1) :
    (1 + x) ^ α ≤ 1 + α * x + (α * x) ^ 2 := by
  sorry

end Gadjev2026Hardy
