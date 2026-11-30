-- Prove2me | Theorems.hex_53.hex_88.Thm_Kyprianou_Ch05_creepingZeroUndershootKernelV1
-- name    : Kyprianou.Ch05.creepingZeroUndershootKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:36:51.869359+00:00
-- url     : https://prove2.me/theorems/538879fa-5764-4f6f-9f36-3b80040228d8
-- title:
--   creepingZeroUndershootKernelV1
-- statement:
--   Zero undershoot requires the pre-jump potential position v=x, a null singleton. The inner integral vanishes for every other v.
-- source:
--   Kyprianou (2006), Chapter 5, Lemma 5.10

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingZeroUndershootKernelV1
    (U Pi : Measure ℝ) (x : ℝ) (hU : U {x} = 0) :
    jumpPotentialKernel U Pi x (Ioi 0) {0} = 0 := by sorry
