-- Prove2me | Theorems.hex_60.hex_fc.Thm_Kyprianou_Ch06_dampedCharacteristicSineArctan
-- name    : Kyprianou.Ch06.dampedCharacteristicSineArctan
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:12:15.856607+00:00
-- url     : https://prove2.me/theorems/60fc429e-8247-4a79-b230-b332844e0783
-- title:
--   Damped characteristic sine integral equals expected arctangent
-- statement:
--   Damped characteristic sine integral equals expected arctangent
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and worked solution p.332; characteristic-function inversion and complex Frullani integral.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem dampedCharacteristicSineArctan
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hInt : IntegrableOn (fun t : ℝ => (charFun Q t).im / t) (Ioi 0))
    (r : ℝ) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ((charFun Q t).im / t)) =
      ∫ x, Real.arctan (x / r) ∂Q := by
  sorry
end Kyprianou.Ch06
