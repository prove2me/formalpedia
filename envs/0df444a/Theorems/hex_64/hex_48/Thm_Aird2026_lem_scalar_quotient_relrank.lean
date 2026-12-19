-- Prove2me | Theorems.hex_64.hex_48.Thm_Aird2026_lem_scalar_quotient_relrank
-- name    : Aird2026.lem_scalar_quotient_relrank
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:30:02.070036+00:00
-- url     : https://prove2.me/theorems/6448f313-7d5a-5bcf-ac44-b07016f63442
-- title:
--   Lemma 4.1 for M_n(Z_m): d(PM_n : PGL_n) = d(M_n : GL_n)
-- statement:
--   For n, m >= 2, the relative rank of PM_n(Z_m) with respect to its units equals the relative rank of M_n(Z_m) with respect to its units.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Lemma 4.1, as applied in Theorem 4.2

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem lem_scalar_quotient_relrank (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    relRank (PMnm n m) (IsUnit.submonoid (PMnm n m)) =
      relRank (Mnm n m) (IsUnit.submonoid (Mnm n m)) := by
  sorry

end Aird2026
