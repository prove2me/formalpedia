-- Prove2me | Theorems.hex_49.hex_63.Thm_Aird2026_cor_proj_comparison_even
-- name    : Aird2026.cor_proj_comparison_even
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:41:22.629289+00:00
-- url     : https://prove2.me/theorems/4963aa3e-0146-5f9d-aa30-d52234829644
-- title:
--   Corollary 5.2: for even n, projectivisation changes neither rank
-- statement:
--   For n, m >= 2 with n even, d(PGL_n(Z_m)) = d(GL_n(Z_m)) and d(PM_n(Z_m)) = d(M_n(Z_m)).
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Corollary 5.2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem cor_proj_comparison_even (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (he : Even n) :
    grank (PGLnm n m) = grank (GLnm n m) ∧ mrank (PMnm n m) = mrank (Mnm n m) := by
  sorry

end Aird2026
