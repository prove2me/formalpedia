-- Prove2me | Theorems.hex_6e.hex_a2.Thm_Gadjev2026Hardy_hardy_finite
-- name    : Gadjev2026Hardy.hardy_finite
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:27.240297+00:00
-- url     : https://prove2.me/theorems/6ea2d779-7bdb-5021-a39d-9cd5fb61c5b4
-- title:
--   Hardy's inequality for finite sequences: q^p is admissible
-- statement:
--   For p > 2 and every n, sum_{k=1}^n ((1/k) sum_{j<=k} a_j)^p <= q^p sum_{k=1}^n a_k^p for every nonnegative a.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Eq. (1.1), finite form

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem hardy_finite {p : ℝ} (hp : 2 < p) (n : ℕ) : IsHardyConst p n (conjExp p ^ p) := by
  sorry

end Gadjev2026Hardy
