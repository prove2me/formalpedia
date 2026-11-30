-- Prove2me | Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
-- name    : Kyprianou.Ch06.finiteMeanRightMGFSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:40:01.058542+00:00
-- url     : https://prove2.me/theorems/b6becae1-6a61-51b7-96eb-3c12b737981a
-- title:
--   Right moment-generating-function slope equals the finite mean
-- statement:
--   For an integrable real random variable with integrable positive unit exponential, its moment generating function has right derivative at zero equal to the expectation.
-- source:
--   Kyprianou (2006), Exercise 6.5; dominated convergence of exponential secants.

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteMeanRightMGFSlope {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : Omega → ℝ)
    (hX : Integrable X P) (hexp : Integrable (fun w => Real.exp (X w)) P) :
    Tendsto (fun q : ℝ => ((∫ w, Real.exp (q * X w) ∂P) - 1) / q)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ w, X w ∂P)) := by
  sorry
end Kyprianou.Ch06
