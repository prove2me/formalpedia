-- Prove2me | Theorems.hex_b9.hex_1d.Thm_Kyprianou_Ch06_gammaRealMomentGeneratingFunction
-- name    : Kyprianou.Ch06.gammaRealMomentGeneratingFunction
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:24:22.801517+00:00
-- url     : https://prove2.me/theorems/b91d3742-45a1-5041-bfd9-584268c0e9d5
-- title:
--   Real gamma moment-generating function
-- statement:
--   For positive shape and rate, the gamma real moment-generating function is integrable throughout r<p and equals (p/(p-r)) to the power of the shape.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem gammaRealMomentGeneratingFunction (a p : Real) (ha : 0 < a) (hp : 0 < p) (r : Real) (hr : r < p) :
    Integrable (fun x : Real => Real.exp (r*x)) (gammaMeasure a p) ∧
    mgf id (gammaMeasure a p) r = (p/(p-r)) ^ a := by
  sorry
end Kyprianou.Ch06
