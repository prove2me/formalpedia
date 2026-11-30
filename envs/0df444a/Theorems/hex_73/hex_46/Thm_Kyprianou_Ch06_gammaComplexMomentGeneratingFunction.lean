-- Prove2me | Theorems.hex_73.hex_46.Thm_Kyprianou_Ch06_gammaComplexMomentGeneratingFunction
-- name    : Kyprianou.Ch06.gammaComplexMomentGeneratingFunction
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:44:22.365916+00:00
-- url     : https://prove2.me/theorems/7346413d-a261-5b85-a780-80def6efe59b
-- title:
--   Complex gamma moment-generating function
-- statement:
--   For positive shape and rate and complex z with real part less than the rate, the gamma complex moment-generating function is the principal power (p/(p-z))^a.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
set_option autoImplicit false
open scoped Topology

namespace Kyprianou.Ch06
theorem gammaComplexMomentGeneratingFunction (a p : Real) (ha : 0 < a) (hp : 0 < p) (z : Complex) (hz : z.re < p) :
    complexMGF id (gammaMeasure a p) z = ((p : Complex) / ((p : Complex)-z)) ^ (a : Complex) := by
  sorry
end Kyprianou.Ch06
