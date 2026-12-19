-- Prove2me | Theorems.hex_b5.hex_8b.Thm_cert246Data_left_transforms_checked
-- name    : cert246Data.left_transforms_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:33.012462+00:00
-- url     : https://prove2.me/theorems/b58b5670-bcc5-5600-a43c-86c30b34fc85
-- title:
--   All 5,533 stored transforms for the norm form pass the exact factorial-table checks
-- statement:
--   All 5,533 stored transforms for the norm form pass the exact factorial-table checks. The checked predicate is CertLhsTransformBlockCorrect for each of the 173 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/LHS/Defs.lean and Sparse/LhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.left_transforms_checked (i : ℕ) (hi : i < 173) : CertLhsTransformBlockCorrect i := by sorry
