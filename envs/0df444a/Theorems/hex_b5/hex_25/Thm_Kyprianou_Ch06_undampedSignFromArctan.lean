-- Prove2me | Theorems.hex_b5.hex_25.Thm_Kyprianou_Ch06_undampedSignFromArctan
-- name    : Kyprianou.Ch06.undampedSignFromArctan
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:12:19.408478+00:00
-- url     : https://prove2.me/theorems/b525ef25-e4e4-5be5-95ce-e40365627838
-- title:
--   Remove exponential damping and take the arctangent sign limit
-- statement:
--   Remove exponential damping and take the arctangent sign limit
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and worked solution p.332; characteristic-function inversion and complex Frullani integral.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem undampedSignFromArctan
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hAtom : Q {0} = 0)
    (hInt : IntegrableOn (fun t : ℝ => (charFun Q t).im / t) (Ioi 0))
    (hDamped : ∀ r : ℝ, 0 < r →
      (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ((charFun Q t).im / t)) =
        ∫ x, Real.arctan (x / r) ∂Q) :
    Q (Ici (0 : ℝ)) = ENNReal.ofReal (1 / 2 +
      (∫ t in Ioi (0 : ℝ), (charFun Q t).im / t) / Real.pi) := by
  sorry
end Kyprianou.Ch06
