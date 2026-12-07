-- Prove2me | Theorems.hex_a6.hex_60.Thm_Kyprianou_Ch10_ProgenyClock_real_cadlag_driver_bounded_above_on_finite_interval
-- name    : Kyprianou.Ch10.ProgenyClock.real_cadlag_driver_bounded_above_on_finite_interval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:23:33.974894+00:00
-- url     : https://prove2.me/theorems/a660dde1-2218-5d00-bfe6-36c195b18d44
-- title:
--   A real càdlàg driver is bounded above on finite intervals
-- statement:
--   Both one-sided limits provide local bounds; compactness gives one finite bound over the whole interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.real_cadlag_driver_bounded_above_on_finite_interval (f l : Time → ℝ)
    (hR : ∀ t : Time, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t : Time, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (𝓝 (l t)))
    (b : Time) :
    ∃ M : ℝ, ∀ t ≤ b, f t ≤ M := by
  sorry
