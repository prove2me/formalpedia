-- Prove2me | Theorems.hex_60.hex_29.Thm_Kyprianou_Ch05_monotoneMarkedCrossingSumExtraV1
-- name    : Kyprianou.Ch05.monotoneMarkedCrossingSumExtraV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:37:53.765311+00:00
-- url     : https://prove2.me/theorems/602932a5-74cd-51e7-91fa-6e2e6e7e8fe5
-- title:
--   Unique monotone crossing sum with arbitrary additional marks
-- statement:
--   The marked strict crossing sum has at most one nonzero term even when additional conditions are imposed on the crossing time.
-- source:
--   Kyprianou (2006), Ch. 5, Exercise 5.4.

import Theorems.hex_4c.hex_a8.Thm_Kyprianou_Ch05_monotoneMarkedCrossingClockUniqueV1
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.monotoneMarkedCrossingSumExtraV1
    (f : NNReal → ℝ) (hm : Monotone f) (x η : ℝ) (A B : Set ℝ)
    (M : NNReal → Prop) (u : ENNReal)
    (hu : u = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t})) :
    let D (t : NNReal) := 0 < t ∧ f t > x ∧ Function.leftLim f t ∈ Icc (0 : ℝ) x ∧
      f t-x ∈ A ∧ x-Function.leftLim f t ∈ B ∧ M t
    (if D u.toNNReal ∧ u ≠ ⊤ then ENNReal.ofReal (Real.exp (-η*u.toReal)) else 0) =
      ∑' t : NNReal, if D t then ENNReal.ofReal (Real.exp (-η*(t : ℝ))) else 0 := by sorry
