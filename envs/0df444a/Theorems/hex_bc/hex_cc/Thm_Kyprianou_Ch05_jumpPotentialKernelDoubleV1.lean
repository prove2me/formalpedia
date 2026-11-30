-- Prove2me | Theorems.hex_bc.hex_cc.Thm_Kyprianou_Ch05_jumpPotentialKernelDoubleV1
-- name    : Kyprianou.Ch05.jumpPotentialKernelDoubleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:56:49.006695+00:00
-- url     : https://prove2.me/theorems/bcccce6a-81f0-5a8c-ba8b-014078d4a436
-- title:
--   jumpPotentialKernelDoubleV1
-- statement:
--   With all positive overshoots and feasible undershoots allowed, the jump kernel is precisely the double integral over pre-jump heights and jump sizes whose crossing interval contains the level.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jumpPotentialKernelDoubleV1
    (U Pi : Measure ℝ) (x : ℝ) (hx : 0 < x) :
    jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) =
      ∫⁻ v, ∫⁻ z, (if 0 ≤ v ∧ v ≤ x ∧ x < v+z then (1 : ENNReal) else 0) ∂Pi ∂U := by sorry
