-- Prove2me | Theorems.hex_a0.hex_f3.Thm_Aird2026_rem_even_proj
-- name    : Aird2026.rem_even_proj
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:06:51.88802+00:00
-- url     : https://prove2.me/theorems/a0f3e2c9-e6b7-5bcc-84a3-607df3f56e77
-- title:
--   Remark 2.5: r_n(m) = r(m) for even n
-- statement:
--   For n, m >= 2 with n even, the rank of U/U^n equals the rank of U = Z_m^x.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Remark 2.5

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem rem_even_proj (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (he : Even n) :
    projUnitRank n m = unitRank m := by
  sorry

end Aird2026
