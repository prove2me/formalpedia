-- Prove2me | Theorems.hex_57.hex_0c.Thm_cert246Data_right_signatures_checked
-- name    : cert246Data.right_signatures_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:24:34.280942+00:00
-- url     : https://prove2.me/theorems/570c6aa4-6b18-5dc4-8e92-0fe7304355ba
-- title:
--   All 1,504 marginal features have signature indices below 272
-- statement:
--   All 1,504 marginal features have signature indices below 272. The checked predicate is CertRhsFeatureSignatureBlockCorrect for each of the 6 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and Sparse/RhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.right_signatures_checked (i : ℕ) (hi : i < 6) : CertRhsFeatureSignatureBlockCorrect i := by sorry
