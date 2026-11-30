-- Prove2me | Theorems.hex_5e.hex_4a.Thm_Kyprianou_Ch05_killedPathClockFiniteTieNullV1
-- name    : Kyprianou.Ch05.killedPathClockFiniteTieNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:45:08.407665+00:00
-- url     : https://prove2.me/theorems/5e4a59a8-8159-5a3c-b6c4-7eeb0f7d04f3
-- title:
--   killedPathClockFiniteTieNullV1
-- statement:
--   The measurable joint law of the entire path and the independent death clock is a product. Every finite-clock equality section is a null singleton of the death law.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPathClockFiniteTieNullV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : (NNReal → ℝ) → ENNReal) (hT : Measurable T) :
    P {w | T (fun t => Y t w) ≠ ⊤ ∧
      T (fun t => Y t w) = (death w : ENNReal)} = 0 := by sorry
