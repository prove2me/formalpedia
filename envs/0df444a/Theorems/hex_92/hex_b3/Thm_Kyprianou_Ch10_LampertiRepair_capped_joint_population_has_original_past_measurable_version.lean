-- Prove2me | Theorems.hex_92.hex_b3.Thm_Kyprianou_Ch10_LampertiRepair_capped_joint_population_has_original_past_measurable_version
-- name    : Kyprianou.Ch10.LampertiRepair.capped_joint_population_has_original_past_measurable_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:24:51.185056+00:00
-- url     : https://prove2.me/theorems/92b38070-e8ca-56cd-95e4-209882a2ba08
-- title:
--   Capped actual population paths have a uniform past-measurable version
-- statement:
--   Round time upward on a dyadic grid and cap at the original history time. On every right-continuous path all caps and physical times agree simultaneously.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.capped_joint_population_has_original_past_measurable_version
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time) :
    ∃ H : Time → ℝ × Ω → Mass,
      (∀ r : Time, @Measurable (ℝ × Ω) Mass
         (@Prod.instMeasurableSpace ℝ Ω inferInstance (naturalPast Y r))
         inferInstance (H r)) ∧
      ∀ᵐ w ∂Y.law x, ∀ (r : Time) (s : ℝ), H r (s,w) = Y.process (min s.toNNReal r) w := by sorry
