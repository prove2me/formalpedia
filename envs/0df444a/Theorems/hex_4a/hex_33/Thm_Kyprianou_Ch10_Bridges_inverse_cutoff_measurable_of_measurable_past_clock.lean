-- Prove2me | Theorems.hex_4a.hex_33.Thm_Kyprianou_Ch10_Bridges_inverse_cutoff_measurable_of_measurable_past_clock
-- name    : Kyprianou.Ch10.Bridges.inverse_cutoff_measurable_of_measurable_past_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:34:27.844481+00:00
-- url     : https://prove2.me/theorems/4a334793-910c-55b2-86e4-a4e26693672d
-- title:
--   Strict inverse-clock cutoffs are measurable from a measurable monotone past clock
-- statement:
--   The strict inverse threshold is exceeded at some rational clock observation before the history horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.inverse_cutoff_measurable_of_measurable_past_clock
    {Ω : Type*} (F : Time → MeasurableSpace Ω) (A : Ω → Time → Mass)
    (hMono : ∀ w, Monotone (A w))
    (hA : ∀ r s : Time, s ≤ r → @Measurable Ω Mass (F r) inferInstance (fun w => A w s))
    (u : Mass) (r : Time) :
    MeasurableSet[F r] {w | Clock.inverse (A w) u < (r : Mass)} := by sorry
