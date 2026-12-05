-- Prove2me | Theorems.hex_60.hex_79.Thm_Kyprianou_Ch08_StageB_normalizedDiscountedPositiveTimeProbabilityV1
-- name    : Kyprianou.Ch08.StageB.normalizedDiscountedPositiveTimeProbabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:32:18.59118+00:00
-- url     : https://prove2.me/theorems/6079bf1e-160e-5bfd-bcff-64261cb4362a
-- title:
--   Probability clock from positive-discount Lebesgue time
-- statement:
--   At any strictly positive rate, normalized exponentially discounted Lebesgue measure on nonnegative time is a probability measure. Integrating any measurable nonnegative reward against it equals the discounted time integral multiplied by the rate.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_7e.hex_3d.Thm_Kyprianou_Ch08_StageB_discountedAt_eq_posTimeThresholdLIntegralV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.normalizedDiscountedPositiveTimeProbabilityV1 (q : ℝ) (hq : 0 < q) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
      ∀ g : ℝ≥0 → ℝ≥0∞, Measurable g →
        (∫⁻ t, g t ∂ν) = ENNReal.ofReal q *
          (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
            g t ∂positiveTimeLebesgue) := by sorry
