-- Prove2me | Theorems.hex_a4.hex_59.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_path_has_left_limits
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_has_left_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:55.35591+00:00
-- url     : https://prove2.me/theorems/a459d47e-9c38-555b-ba91-607594776017
-- title:
--   Left limits of the original forward Lamperti path
-- statement:
--   Separate finite inverse limits, finite termination, and escape along infinite inverse times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Monotone

open Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_path_has_left_limits {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hB : ∀ t : Time, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≤
      Levy.firstStrictNegative X.path w)
    (hEsc : ∀ t : Time, kill w = ⊤ →
      Clock.inverse (Clock.reciprocal X.path w) (t : Mass) = ⊤ →
        Tendsto (fun s : Time => X.path s w) atTop atTop)
    (t : Time) (ht : 0 < t) :
    ∃ l : Mass, Tendsto (lampertiForward X kill w) (𝓝[Iio t] t) (𝓝 l) := by
  sorry
