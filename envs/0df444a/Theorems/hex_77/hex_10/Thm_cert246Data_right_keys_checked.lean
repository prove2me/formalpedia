-- Prove2me | Theorems.hex_77.hex_10.Thm_cert246Data_right_keys_checked
-- name    : cert246Data.right_keys_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:15.461937+00:00
-- url     : https://prove2.me/theorems/7710db2d-0d2f-5962-8973-a7b038b20b08
-- title:
--   All 6,057 marginal transform keys have valid group and target indices
-- statement:
--   All 6,057 marginal transform keys have valid group and target indices. The checked predicate is CertRhsKeysBlockCorrect for each of the 24 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and Sparse/RhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_keys_checked (i : ℕ) (hi : i < 24) : CertRhsKeysBlockCorrect i := by sorry
