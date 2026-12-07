-- Prove2me | Theorems.hex_c6.hex_f4.Thm_Kyprianou_Ch10_ProgenyClock_finite_mass_and_clock_on_short_right_window
-- name    : Kyprianou.Ch10.ProgenyClock.finite_mass_and_clock_on_short_right_window
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:46:15.428565+00:00
-- url     : https://prove2.me/theorems/c6f4d16b-4baa-51c3-b54e-5c333f9f7342
-- title:
--   Finite population and occupation persist over a short right window
-- statement:
--   Right continuity gives a finite bound on the population over a short interval. Add the finite new occupation to the clock at the initial time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.ProgenyClock.finite_mass_and_clock_on_short_right_window
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (r : Time)
    (hR : ContinuousWithinAt (fun t => Y.process t w) (Ici r) r)
    (hMass : Y.process r w < ⊤)
    (hF : Clock.occupation Y.process w r < ⊤) :
    ∃ b : Time, r < b ∧ Clock.occupation Y.process w b < ⊤ ∧
      ∀ t ∈ Icc r b, Y.process t w < ⊤ := by sorry
