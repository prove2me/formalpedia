-- Prove2me | Theorems.hex_c0.hex_6a.Thm_Kyprianou_Ch05_pathClockStoppedMarkAEMeasurableV1
-- name    : Kyprianou.Ch05.pathClockStoppedMarkAEMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:46:44.330044+00:00
-- url     : https://prove2.me/theorems/c06a6c9d-a823-546c-b02e-a51618c8cfe2
-- title:
--   pathClockStoppedMarkAEMeasurableV1
-- statement:
--   The universal measurable right-time evaluation gives jointly measurable stopped marks and shifted future path versions, which agree on the common cadlag event.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.pathClockStoppedMarkAEMeasurableV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P)
    (T : (NNReal → ℝ) → ENNReal) (hT : Measurable T) :
    let r := fun w => (T (fun u => Y u w)).toNNReal
    let I := fun w => (r w,Y (r w) w)
    let V := fun w u => Y (r w+u) w-Y (r w) w
    AEMeasurable I P ∧ AEMeasurable V P := by sorry
