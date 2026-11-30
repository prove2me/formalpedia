-- Prove2me | Theorems.hex_c5.hex_6e.Thm_Kyprianou_Ch06_stableCharacteristicNonnegativeProbability
-- name    : Kyprianou.Ch06.stableCharacteristicNonnegativeProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:51:45.570226+00:00
-- url     : https://prove2.me/theorems/c56e4ae2-c509-5d88-8997-7533b0ea268d
-- title:
--   Sign inversion for the spectrally negative stable characteristic function
-- statement:
--   Sign inversion for the spectrally negative stable characteristic function
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and worked solution p.332. Fourier inversion of the spectrally negative stable characteristic function.

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stableCharacteristicNonnegativeProbability
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (alpha : ℝ)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hChar : ∀ u : ℝ, charFun Q u =
      Complex.exp (((u : ℂ) * Complex.I) ^ (alpha : ℂ))) :
    Q (Set.Ici (0 : ℝ)) = ENNReal.ofReal (1 / alpha) := by
  sorry
end Kyprianou.Ch06
