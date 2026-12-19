-- Prove2me | Theorems.hex_80.hex_a1.Thm_cert246Data_right_sources_checked
-- name    : cert246Data.right_sources_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:24:33.02533+00:00
-- url     : https://prove2.me/theorems/80a1515d-afab-5815-8ebb-df92cab67940
-- title:
--   All 1,295 source labels pass the marginal feature key checks
-- statement:
--   All 1,295 source labels pass the marginal feature key checks. The checked predicate is CertRhsFeatureKeyBlockCorrect for each of the 41 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and Sparse/RhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_sources_checked (i : ℕ) (hi : i < 41) : CertRhsFeatureKeyBlockCorrect i := by sorry
