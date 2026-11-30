-- Prove2me | Theorems.hex_4b.hex_ca.Thm_Kyprianou_Ch05_largeOvershootKernelUpperV1
-- name    : Kyprianou.Ch05.largeOvershootKernelUpperV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:59:37.633593+00:00
-- url     : https://prove2.me/theorems/4bca3be7-a073-4bb3-9570-5bf243a545c4
-- title:
--   Positive overshoot tail kernel is bounded by potential mass times Levy tail
-- statement:
--   Positive overshoot tail kernel is bounded by potential mass times Levy tail
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.largeOvershootKernelUpperV1 (U Pi : Measure Real) (x r : Real) :
    jumpPotentialKernel U Pi x (Ioi r) (Icc 0 x) ≤ U (Icc 0 x)*Pi (Ioi r) := by sorry
