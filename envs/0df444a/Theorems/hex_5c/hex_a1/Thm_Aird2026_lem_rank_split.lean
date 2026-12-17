-- Prove2me | Theorems.hex_5c.hex_a1.Thm_Aird2026_lem_rank_split
-- name    : Aird2026.lem_rank_split
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:28:06.188869+00:00
-- url     : https://prove2.me/theorems/5ca1d8d5-e092-5ca0-b5aa-e662950f4c09
-- title:
--   Cited in Lemma 4.1 ([AS, Lemma 3.1]): d(N) = d(N^x) + d(N : N^x)
-- statement:
--   For every finite monoid N, its monoid rank equals the rank of its unit group plus its relative rank with respect to the units.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Proof of Lemma 4.1, citing Araujo and Schneider, Lemma 3.1

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem lem_rank_split (N : Type) [Monoid N] [Finite N] :
    mrank N = grank Nˣ + relRank N (IsUnit.submonoid N) := by
  sorry

end Aird2026
