-- Prove2me | Theorems.hex_c0.hex_8e.Thm_cert246Data_left_keys_checked
-- name    : cert246Data.left_keys_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:43.36074+00:00
-- url     : https://prove2.me/theorems/c08eb316-8ec7-5de4-8dbe-e27f68a56ceb
-- title:
--   All 5,533 sparse norm keys have valid degree groups and signature targets
-- statement:
--   All 5,533 sparse norm keys have valid degree groups and signature targets. The checked predicate is CertLhsKeysBlockCorrect for each of the 22 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/LHS/Defs.lean and Sparse/LhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.left_keys_checked (i : ℕ) (hi : i < 22) : CertLhsKeysBlockCorrect i := by sorry
