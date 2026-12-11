-- Prove2me | Theorems.hex_50.hex_ee.Thm_StableMatchingBounds_geometricBenchmarkC0_lt_log_3332
-- name    : StableMatchingBounds.geometricBenchmarkC0_lt_log_3332
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:29:31.688859+00:00
-- url     : https://prove2.me/theorems/50ee6072-5950-5868-bb16-72a84ab7b45d
-- title:
--   The benchmark is below $\log(3.332)$
-- statement:
--   For the geometric benchmark,
--
--   $$
--   C_0<\log(3332/1000).
--   $$
--
--   Both the logarithm and inequality are statements over the reals with an exact rational argument.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/GeometricBenchmark.lean#L241-L248
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma B.5 (corresponding result or component), PDF page 52, https://arxiv.org/pdf/2611.06604v1#page=52

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_11.hex_4d.Def_StableMatchingBounds_Numerics_GeometricBenchmark
import Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation

open Filter Topology Asymptotics

open StableMatchingBounds

theorem StableMatchingBounds.geometricBenchmarkC0_lt_log_3332 :
    geometricBenchmarkC0 < Real.log (3.332 : ℝ) := by sorry
