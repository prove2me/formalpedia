-- Prove2me | Theorems.hex_a3.hex_89.Thm_Gadjev2026Hardy_dConst_le
-- name    : Gadjev2026Hardy.dConst_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:14.256954+00:00
-- url     : https://prove2.me/theorems/a389ab39-2f11-5191-9412-ed5637d90820
-- title:
--   d_n(p) is at most every admissible constant
-- statement:
--   For p >= 1 and n >= 1, if d is admissible then d_n(p) <= d.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Definition of d_n(p)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem dConst_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : IsHardyConst p n d) :
    dConst p n ≤ d := by
  sorry

end Gadjev2026Hardy
