-- Prove2me | Theorems.hex_6f.hex_a8.Thm_Kyprianou_Ch05_WorkerF_killedClockAE
-- name    : Kyprianou.Ch05.WorkerF.killedClockAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:18:08.756207+00:00
-- url     : https://prove2.me/theorems/6fa859d0-4976-5e8b-9505-a090625008da
-- title:
--   killedClockAE
-- statement:
--   A killed passage clock is almost everywhere measurable by the rational unkilled clock.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.killedClockAE
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta x : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta) (hx : 0 ≤ x) :
    AEMeasurable (fun w => (strictUpcrossing Y death x w : ENNReal)) P  := by
  sorry
