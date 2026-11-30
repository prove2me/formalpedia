-- Prove2me | Theorems.hex_a5.hex_78.Thm_Kyprianou_Ch05_creepingMeasureBoundFromDensityV1
-- name    : Kyprianou.Ch05.creepingMeasureBoundFromDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:04:18.656148+00:00
-- url     : https://prove2.me/theorems/a57838ae-76fb-5321-b1e6-b33595303510
-- title:
--   creepingMeasureBoundFromDensityV1
-- statement:
--   The creeping density is bounded above by one, hence the positive potential density is bounded above by the reciprocal of drift.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), near-zero creeping

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.creepingMeasureBoundFromDensityV1
    (p : ℝ → ℝ) (V : Measure ℝ) (d : ℝ) (hd : 0 < d)
    (hp : ∀ x : ℝ, 0 < x → p x ≤ 1)
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V) :
    V ≤ (ENNReal.ofReal d)⁻¹ • (volume : Measure ℝ) := by sorry
