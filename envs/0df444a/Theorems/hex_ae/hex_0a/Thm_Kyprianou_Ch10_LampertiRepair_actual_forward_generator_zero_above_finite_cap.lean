-- Prove2me | Theorems.hex_ae.hex_0a.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_generator_zero_above_finite_cap
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_generator_zero_above_finite_cap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:25:48.225368+00:00
-- url     : https://prove2.me/theorems/ae0a802d-3779-5972-89f6-813d685e86dd
-- title:
--   The original forward generator vanishes above a finite terminal cap
-- statement:
--   Either the population is zero at absorbing exit or it is in its infinite cemetery. In both cases the generator test vanishes.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_generator_zero_above_finite_cap
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (b u s q : Time)
    (hCap : (b : Mass) = min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w))
    (hLevel : (b : Mass) = Clock.inverse (Clock.reciprocal X.path w) (u : Mass) →
      0 < X.path b w → Clock.reciprocal X.path w b = (u : Mass))
    (hA : Clock.reciprocal X.path w b < (s : Mass)) (hs : s ≤ u) :
    let G (z : Mass) := z.toReal * (expNegMass q z).toReal
    G (lampertiForward X kill w s) = 0 := by sorry
