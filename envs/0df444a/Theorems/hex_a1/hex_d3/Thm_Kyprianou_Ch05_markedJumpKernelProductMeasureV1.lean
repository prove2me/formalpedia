-- Prove2me | Theorems.hex_a1.hex_d3.Thm_Kyprianou_Ch05_markedJumpKernelProductMeasureV1
-- name    : Kyprianou.Ch05.markedJumpKernelProductMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:54:49.340722+00:00
-- url     : https://prove2.me/theorems/a1d3489d-94a0-42be-8801-ed1970fd5447
-- title:
--   The marked crossing kernel is a pushforward of the restricted product measure
-- statement:
--   The marked crossing kernel is a pushforward of the restricted product measure
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.markedJumpKernelProductMeasureV1 (U Pi : Measure Real) [SigmaFinite Pi] (x : Real)
    (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.map (fun p : Real × Real => (p.2-(x-p.1),x-p.1))
      ((U.prod Pi).restrict {p : Real × Real | 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2}))
      (A ×ˢ B) = jumpPotentialKernel U Pi x A B := by sorry
