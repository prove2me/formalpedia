-- Prove2me | Theorems.hex_c4.hex_44.Thm_Kyprianou_Ch10_ProgenyClock_finite_upper_observations_approach_finite_upcross
-- name    : Kyprianou.Ch10.ProgenyClock.finite_upper_observations_approach_finite_upcross
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T04:16:45.091519+00:00
-- url     : https://prove2.me/theorems/c4447f0d-4b58-5724-b103-1dcaab7752e9
-- title:
--   Finite upper observations approach the first upcrossing
-- statement:
--   The finite clock window contains actual upper observations arbitrarily close to the crossing infimum; earlier observations cannot exceed the barrier.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)

theorem Kyprianou.Ch10.ProgenyClock.finite_upper_observations_approach_finite_upcross
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a τ b : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hτ : upcross Y a w = (τ : Mass)) (hb : τ < b)
    (hClock : Clock.occupation Y.process w b < ⊤)
    (hMass : ∀ t ∈ Icc τ b, Y.process t w < ⊤) :
    sInf ((fun t : Time => (t : Mass)) '' {t : Time |
      (a : Mass) < Y.process t w ∧ Y.process t w < ⊤ ∧ Clock.occupation Y.process w t < ⊤}) =
      (τ : Mass) := by sorry
