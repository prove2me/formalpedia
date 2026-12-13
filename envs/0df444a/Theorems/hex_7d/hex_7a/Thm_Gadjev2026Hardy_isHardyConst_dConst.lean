-- Prove2me | Theorems.hex_7d.hex_7a.Thm_Gadjev2026Hardy_isHardyConst_dConst
-- name    : Gadjev2026Hardy.isHardyConst_dConst
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:00.650232+00:00
-- url     : https://prove2.me/theorems/7d7a7873-9e76-53cb-ad58-f65f0a64efb8
-- title:
--   The best constant d_n(p) is admissible
-- statement:
--   For p >= 1 and n >= 1, sum ((1/k) sum_{j<=k} a_j)^p <= d_n(p) sum a_k^p for every nonnegative a (the infimum is attained).
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Section 3

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem isHardyConst_dConst {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (_hn : 1 ≤ n) :
    IsHardyConst p n (dConst p n) := by
  sorry

end Gadjev2026Hardy
