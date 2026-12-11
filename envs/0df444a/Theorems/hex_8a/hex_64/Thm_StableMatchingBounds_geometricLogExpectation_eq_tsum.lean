-- Prove2me | Theorems.hex_8a.hex_64.Thm_StableMatchingBounds_geometricLogExpectation_eq_tsum
-- name    : StableMatchingBounds.geometricLogExpectation_eq_tsum
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:26:52.053813+00:00
-- url     : https://prove2.me/theorems/8a64e6da-76fe-5165-bb24-03e5912ec687
-- title:
--   Series for the logarithm of a sum of two geometric variables
-- statement:
--   For $0<x<1$, take independent geometric variables $G_1,G_2$ on the nonnegative integers with success probability $x$. The logarithmic expectation satisfies
--
--   $$
--   g(x)=\mathbb E\log(1+G_1+G_2)=\sum_{k\ge0}(k+1)x^2(1-x)^k\log(k+1).
--   $$
--
--   This makes the fixed-priority benchmark explicit.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean#L174-L185
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma 3.10 (conditional series in the proof), PDF page 19, https://arxiv.org/pdf/2611.06604v1#page=19

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds

theorem StableMatchingBounds.geometricLogExpectation_eq_tsum {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    geometricLogExpectation x =
      ∑' k : ℕ, (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) := by sorry
