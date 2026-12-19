-- Prove2me | Theorems.hex_a7.hex_fa.Thm_cert246Data_right_radial_checked
-- name    : cert246Data.right_radial_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:24:33.03259+00:00
-- url     : https://prove2.me/theorems/a7fa3ea9-1af4-58c2-9a98-8fbf3aed798b
-- title:
--   Exact radial checks on the marginal table from index 4,998 through 10,403
-- statement:
--   Exact radial checks on the marginal table from index 4,998 through 10,403. The checked predicate is CertRhsRadialBlockCorrect for each of the 43 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and Sparse/RhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_radial_checked (i : ℕ) (hi : i < 43) : CertRhsRadialBlockCorrect i := by sorry
