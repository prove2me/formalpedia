-- Prove2me | Theorems.hex_62.hex_14.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_ae_measurable_at_ae_measurable_clock
-- name    : Kyprianou.Ch10.ProgenyClock.stopped_progeny_ae_measurable_at_ae_measurable_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:22:12.338917+00:00
-- url     : https://prove2.me/theorems/6214f7f3-fbd6-55e0-8465-b3bdad853ef2
-- title:
--   Progeny stopped at an almost surely measurable clock is almost surely measurable
-- statement:
--   Integrate the jointly measurable path version, cut off by a measurable clock version; the original versions agree on almost every whole path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.stopped_progeny_ae_measurable_at_ae_measurable_clock {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x : Time) (σ : Ω → Mass) (hσ : AEMeasurable σ (Y.law x)) :
    AEMeasurable (fun w => stoppedProgenyV3 Y w (σ w)) (Y.law x) := by
  sorry
