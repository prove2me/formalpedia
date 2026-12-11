-- Prove2me | Theorems.hex_9d.hex_bf.Thm_StableMatchingBounds_geometricMeasure_prod_one_add_sum_eq
-- name    : StableMatchingBounds.geometricMeasure_prod_one_add_sum_eq
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:26:43.221011+00:00
-- url     : https://prove2.me/theorems/9dbf97a3-caf3-56a5-ac99-1081163331e5
-- title:
--   Distribution of one plus two geometric variables
-- statement:
--   For $0<x<1$, let $G_1,G_2$ be independent geometric variables on the nonnegative integers with success probability $x$. For every natural $j>0$,
--
--   $$
--   \mathbb P(1+G_1+G_2=j)=jx^2(1-x)^{j-1}.
--   $$
--
--   This is the mass formula underlying the log expectation series.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean#L64-L114
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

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

theorem StableMatchingBounds.geometricMeasure_prod_one_add_sum_eq {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) (hj : 0 < j) :
    let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (μ.prod μ) {g : ℕ × ℕ | 1 + g.1 + g.2 = j} =
      ENNReal.ofReal ((j : ℝ) * x ^ 2 * (1 - x) ^ (j - 1)) := by sorry
