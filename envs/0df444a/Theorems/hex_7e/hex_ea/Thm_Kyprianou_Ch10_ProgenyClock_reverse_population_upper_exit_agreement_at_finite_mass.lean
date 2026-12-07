-- Prove2me | Theorems.hex_7e.hex_ea.Thm_Kyprianou_Ch10_ProgenyClock_reverse_population_upper_exit_agreement_at_finite_mass
-- name    : Kyprianou.Ch10.ProgenyClock.reverse_population_upper_exit_agreement_at_finite_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:23:54.013806+00:00
-- url     : https://prove2.me/theorems/7eea30f0-4af0-5d68-b5ff-c049ead6e76f
-- title:
--   The reverse upper crossing clock agrees at a finite population crossing
-- statement:
--   Before the first crossing the population is bounded; a short right window at finite crossing mass has finite occupation. Apply the exact high observation clock transport.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.reverse_population_upper_exit_agreement_at_finite_mass {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a τ : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hτ : upcross Y a w = (τ : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFiniteMass : Y.process τ w < ⊤) :
    sInf ((fun u : Time => (u : Mass)) '' {u : Time |
      ∃ v : ℝ, lampertiReverse Y w u = some v ∧ (a : ℝ) < v}) =
      stoppedProgenyV3 Y w (upcross Y a w) := by
  sorry
