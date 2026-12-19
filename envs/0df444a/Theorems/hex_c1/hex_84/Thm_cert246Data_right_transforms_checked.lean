-- Prove2me | Theorems.hex_c1.hex_84.Thm_cert246Data_right_transforms_checked
-- name    : cert246Data.right_transforms_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:32.208272+00:00
-- url     : https://prove2.me/theorems/c18416cd-3dbe-5fd5-8cd1-21c6ef0c6c61
-- title:
--   All 6,057 sparse marginal transforms pass the 49-dimensional moment checks
-- statement:
--   All 6,057 sparse marginal transforms pass the 49-dimensional moment checks. The checked predicate is CertRhsTransformBlockCorrect for each of the 190 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and Sparse/RhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_transforms_checked (i : ℕ) (hi : i < 190) : CertRhsTransformBlockCorrect i := by sorry
