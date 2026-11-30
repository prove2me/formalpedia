-- Prove2me | Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
-- name    : Kyprianou.Ch05.jointMonotonePassageClockBorelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:25.027452+00:00
-- url     : https://prove2.me/theorems/69095e89-597f-4a52-9422-616922237843
-- title:
--   jointMonotonePassageClockBorelV1
-- statement:
--   A countable rational infimum gives a jointly measurable strict passage clock for every positive spatial level on monotone paths starting at zero.
-- source:
--   Kyprianou (2006), Chapter 5, strict passage

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.jointMonotonePassageClockBorelV1 :
    ∃ T : ℝ × (NNReal → ℝ) → ENNReal, Measurable T ∧
      ∀ (x : ℝ) (f : NNReal → ℝ), 0 < x → Monotone f → f 0 = 0 →
        T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
          {t : NNReal | 0 < t ∧ x < f t}) := by sorry
