-- Prove2me | Theorems.hex_89.hex_7f.Thm_Kyprianou_Ch06_closedPositiveProbabilityFromCharFunSignIntegral
-- name    : Kyprianou.Ch06.closedPositiveProbabilityFromCharFunSignIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:57:06.375997+00:00
-- url     : https://prove2.me/theorems/897f99c7-b57c-45c6-8df9-1c612b0f9aa6
-- title:
--   Closed positive probability from a decaying characteristic function and integrable sine transform
-- statement:
--   Closed positive probability from a decaying characteristic function and integrable sine transform
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and worked solution p.332; characteristic-function inversion and complex Frullani integral.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem closedPositiveProbabilityFromCharFunSignIntegral
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hDecay : Tendsto (charFun Q) atTop (nhds (0 : ℂ)))
    (hInt : IntegrableOn (fun t : ℝ => (charFun Q t).im / t) (Ioi 0)) :
    Q (Ici (0 : ℝ)) = ENNReal.ofReal (1 / 2 +
      (∫ t in Ioi (0 : ℝ), (charFun Q t).im / t) / Real.pi) := by
  sorry
end Kyprianou.Ch06
