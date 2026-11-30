-- Prove2me | Theorems.hex_93.hex_59.Thm_Kyprianou_Ch05_smallPrelevelLargeOvershootKernelLowerV1
-- name    : Kyprianou.Ch05.smallPrelevelLargeOvershootKernelLowerV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:46.412971+00:00
-- url     : https://prove2.me/theorems/93599c1d-91ff-49ed-83ec-f30cd3cd8901
-- title:
--   Lower bound for small pre-crossing level and large overshoot
-- statement:
--   Lower bound for small pre-crossing level and large overshoot
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.smallPrelevelLargeOvershootKernelLowerV1 (U Pi : Measure Real) (x a m : Real)
    (hx : 0 < x) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 < m) :
    U (Icc 0 (a*x)) * Pi (Ioi ((1+m)*x)) ≤
      jumpPotentialKernel U Pi x (Ioi (m*x)) (Icc ((1-a)*x) x) := by sorry
