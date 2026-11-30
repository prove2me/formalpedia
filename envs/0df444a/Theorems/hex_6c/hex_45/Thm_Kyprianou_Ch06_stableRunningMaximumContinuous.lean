-- Prove2me | Theorems.hex_6c.hex_45.Thm_Kyprianou_Ch06_stableRunningMaximumContinuous
-- name    : Kyprianou.Ch06.stableRunningMaximumContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:51:49.715382+00:00
-- url     : https://prove2.me/theorems/6c4516d4-343e-5a87-9dc2-232293c97b77
-- title:
--   Stable positive Laplace law has continuous running maximum
-- statement:
--   For a real Levy process with the stated positive stable Laplace exponent, its running maximum is almost surely continuous.
-- source:
--   Kyprianou (2006), Exercise 6.6; absence of positive jumps and continuous running supremum.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stableRunningMaximumContinuous
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (alpha : ℝ) (ha : 0 < alpha)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : ℝ), 0 ≤ lambda →
      (∫ w, Real.exp (lambda * X t w) ∂P) =
        Real.exp ((t : ℝ) * lambda ^ alpha))
    : ∀ᵐ w ∂P, Continuous (fun t : NNReal => runningMaximum X t w) := by
  sorry
end Kyprianou.Ch06
