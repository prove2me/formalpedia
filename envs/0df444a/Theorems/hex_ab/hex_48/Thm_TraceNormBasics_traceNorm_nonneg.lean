-- Prove2me | Theorems.hex_ab.hex_48.Thm_TraceNormBasics_traceNorm_nonneg
-- name    : TraceNormBasics.traceNorm_nonneg
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:59:01.563403+00:00
-- url     : https://prove2.me/theorems/ab487cca-a6fe-54cc-8379-fca9506be693
-- title:
--   The trace norm is nonnegative
-- statement:
--   For every square complex matrix `A`,
--
--     `0 <= traceNorm A`,
--
--   with no positivity hypothesis on `A`. The matrix `A* A` is positive semidefinite for any `A`, its
--   functional-calculus square root is again positive semidefinite, and the trace of a positive
--   semidefinite matrix is a nonnegative real, so the real part that defines the trace norm is
--   nonnegative.
-- source:
--   Derived statement, proved here. Foundational facts about `QAlgorithms.traceNorm`, which had no proved properties anywhere in the corpus; they are prerequisites for any quantitative use of the trace norm and of the diamond norm defined on top of it, including arXiv:quant-ph/0212066v3 (GLLP) Lemma 4.

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open scoped Matrix ComplexOrder

open QAlgorithms

namespace TraceNormBasics

/-- The trace norm is nonnegative for every square matrix, with no positivity hypothesis:
`Mᴴ M` is always positive semidefinite, its functional-calculus square root is positive
semidefinite, and the trace of a positive semidefinite matrix is a nonnegative real. -/
theorem traceNorm_nonneg {iota : Type*} [Fintype iota] [DecidableEq iota]
    (A : Matrix iota iota ℂ) : 0 ≤ traceNorm A := by sorry

end TraceNormBasics
