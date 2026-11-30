-- Prove2me | Theorems.hex_6c.hex_fc.Thm_Kyprianou_Ch05_WorkerF_potentialCumulativeZeroRight
-- name    : Kyprianou.Ch05.WorkerF.potentialCumulativeZeroRight
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:22:18.954054+00:00
-- url     : https://prove2.me/theorems/6cfc9b51-6596-48b7-93c7-2e492375ea36
-- title:
--   potentialCumulativeZeroRight
-- statement:
--   Continuity from above at the origin gives vanishing cumulative potential mass whenever the nonpositive half-line has zero mass.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.potentialCumulativeZeroRight
    (V : Measure ℝ) [IsFiniteMeasure V] (hV : V (Iic 0) = 0) :
    Tendsto (fun x : ℝ => (V (Iic x)).toReal) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  sorry
