-- Prove2me | Theorems.hex_85.hex_92.Thm_Kyprianou_Ch06_runningMaximumRegenerationFromClock
-- name    : Kyprianou.Ch06.runningMaximumRegenerationFromClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:18:30.340209+00:00
-- url     : https://prove2.me/theorems/8592ced2-7160-5427-8fa7-f254dbbd9c46
-- title:
--   Running maximum inherits the local-time regeneration law
-- statement:
--   For a path process starting at zero almost surely with bounded compact prefixes, the running maximum clock inherits the regeneration law of any regenerating local time through a measurable coordinate transformation.
-- source:
--   Kyprianou (2006), Exercise 6.6 and Theorem 6.7.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem runningMaximumRegenerationFromClock {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hL : LocalTimeRegeneration P F X L)
    (hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t)) :
    LocalTimeRegeneration P F X (fun t w => (runningMaximum X t w).toNNReal) := by
  sorry
end Kyprianou.Ch06
