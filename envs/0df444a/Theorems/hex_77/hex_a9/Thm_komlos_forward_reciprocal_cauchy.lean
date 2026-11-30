-- Prove2me | Theorems.hex_77.hex_a9.Thm_komlos_forward_reciprocal_cauchy
-- name    : komlos_forward_reciprocal_cauchy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:55:28.993466+00:00
-- url     : https://prove2.me/theorems/77a9e7ab-aa66-5998-8f66-7eae0791fb1b
-- title:
--   Forward convex combinations are Cauchy in the compactified reciprocal coordinate
-- statement:
--   For measurable nonnegative extended-real random variables on a probability space, choose measurable forward finite convex combinations such that their reciprocal coordinates (1+x)⁻¹ are Cauchy in mean square. Use the proved abstract komlos_convex lemma over NNReal and the quantitative Jensen gap for the reciprocal transform.
-- source:
--   Source-faithful decomposition of komlos_ennreal; reciprocal compactification and quantitative Jensen gap.

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.ENNReal.Action
import Mathlib.Analysis.Convex.Hull
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem komlos_forward_reciprocal_cauchy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, Measurable (X n))
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∃ Y : ℕ → Ω → ℝ≥0∞,
      (∀ n, Y n ∈ convexHull ℝ≥0∞ (Set.range fun m ↦ X (n + m))) ∧
      (∀ n, Measurable (Y n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n m, N ≤ n → N ≤ m →
        (∫ ω, (((1 + Y n ω)⁻¹ : ℝ≥0∞).toReal -
          ((1 + Y m ω)⁻¹ : ℝ≥0∞).toReal)^2 ∂P) < ε := by sorry
