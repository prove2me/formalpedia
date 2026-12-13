-- Prove2me | Theorems.hex_6d.hex_95.Thm_Gadjev2026Hardy_one_le_of_isHardyConst
-- name    : Gadjev2026Hardy.one_le_of_isHardyConst
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:24.72823+00:00
-- url     : https://prove2.me/theorems/6d95e8fc-9f73-5b00-a8f8-02449455d9cd
-- title:
--   Every admissible constant is >= 1
-- statement:
--   For p > 0 and n >= 1, every constant d for which the finite Hardy inequality holds satisfies d >= 1 (test a = e_1).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Definition of d_n(p)

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem one_le_of_isHardyConst {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {d : ℝ}
    (hd : IsHardyConst p n d) : 1 ≤ d := by
  sorry

end Gadjev2026Hardy
