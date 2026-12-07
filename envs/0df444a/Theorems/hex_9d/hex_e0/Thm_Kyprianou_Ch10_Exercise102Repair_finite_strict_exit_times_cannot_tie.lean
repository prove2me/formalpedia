-- Prove2me | Theorems.hex_9d.hex_e0.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_exit_times_cannot_tie
-- name    : Kyprianou.Ch10.Exercise102Repair.finite_strict_exit_times_cannot_tie
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:02:31.534185+00:00
-- url     : https://prove2.me/theorems/9de08525-813b-5604-91c9-099b416bd062
-- title:
--   Separated strict exit clocks cannot tie at a finite time
-- statement:
--   Right continuity would force the same position at their common finite time to be below the lower threshold and above the upper threshold.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.finite_strict_exit_times_cannot_tie (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t) (y z : ℝ) (hyz : y < z)
    (hFin : sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < f t.toNNReal} ≠ ⊤) :
    sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < y} ≠
      sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ z < f t.toNNReal} := by sorry
