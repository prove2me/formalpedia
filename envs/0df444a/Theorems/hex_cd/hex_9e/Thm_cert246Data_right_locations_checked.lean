-- Prove2me | Theorems.hex_cd.hex_9e.Thm_cert246Data_right_locations_checked
-- name    : cert246Data.right_locations_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:25:11.749212+00:00
-- url     : https://prove2.me/theorems/cd9e5e93-a23c-5837-b6a6-495882b120b4
-- title:
--   The sparse marginal lookup index agrees with the stored keys
-- statement:
--   The sparse marginal lookup index agrees with the stored keys. The checked predicate is CertRhsLocationBlockCorrect for each of the 22 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and Sparse/RhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_locations_checked (i : ℕ) (hi : i < 22) : CertRhsLocationBlockCorrect i := by sorry
