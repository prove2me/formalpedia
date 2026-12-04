-- Prove2me | Theorems.hex_a5.hex_57.Thm_Kyprianou_Ch07_renewalBandBoundsFromTwoRealLaplaceTestsV1
-- name    : Kyprianou.Ch07.renewalBandBoundsFromTwoRealLaplaceTestsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T05:58:59.822932+00:00
-- url     : https://prove2.me/theorems/a557822c-eaf4-585b-9fe8-08625fb3db66
-- title:
--   Half-open renewal band comparison from two Laplace tests
-- statement:
--   Let U be a measure on the nonnegative reals and x>0. Suppose exp(−y/x) is integrable against U, and the integral of exp(−2y/x) is at least half the integral L of exp(−y/x). Then U([0,x)) is finite, and its mass lies between (1/2−e⁻¹)L and eL.
-- source:
--   Deterministic renewal comparison for Doney (2007), Fluctuation Theory for Lévy Processes, §6.2.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped NNReal ENNReal

set_option autoImplicit false

namespace Kyprianou.Ch07

/-- If the exponential Laplace test at twice the rate is at least half that
at the original rate, the half-open renewal band is comparable to the
original test. Finiteness of the band follows from integrability at the
original rate. No probabilistic model is needed. -/
theorem renewalBandBoundsFromTwoRealLaplaceTestsV1
    (U : Measure NNReal) (x : NNReal) (hx : 0 < x)
    (hI : Integrable (fun y : NNReal => Real.exp (-((y : ℝ) / (x : ℝ)))) U)
    (hTwo : (∫ y : NNReal, Real.exp (-((y : ℝ) / (x : ℝ))) ∂U) / 2 ≤
      ∫ y : NNReal, Real.exp (-(2 * (y : ℝ) / (x : ℝ))) ∂U) :
    U (Iio x) < ⊤ ∧
      (1 / 2 - Real.exp (-1)) *
        (∫ y : NNReal, Real.exp (-((y : ℝ) / (x : ℝ))) ∂U) ≤ U.real (Iio x) ∧
      U.real (Iio x) ≤ Real.exp 1 *
        (∫ y : NNReal, Real.exp (-((y : ℝ) / (x : ℝ))) ∂U) := by
  sorry

end Kyprianou.Ch07
