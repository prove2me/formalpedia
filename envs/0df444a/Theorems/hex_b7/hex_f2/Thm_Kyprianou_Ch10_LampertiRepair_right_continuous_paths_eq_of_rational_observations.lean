-- Prove2me | Theorems.hex_b7.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_paths_eq_of_rational_observations
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_paths_eq_of_rational_observations
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:38:49.668774+00:00
-- url     : https://prove2.me/theorems/b7f2b0d1-295c-5d73-b3ff-738bb1f1506d
-- title:
--   Rational observations determine the entire right-continuous path
-- statement:
--   If two values differ, right continuity places their pairs in the open complement of the diagonal at a nearby rational time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_paths_eq_of_rational_observations
    {α : Type*} [TopologicalSpace α] [T2Space α]
    (f g : ℝ≥0 → α)
    (hf : ∀ t, Tendsto f (𝓝[Set.Ici t] t) (𝓝 (f t)))
    (hg : ∀ t, Tendsto g (𝓝[Set.Ici t] t) (𝓝 (g t)))
    (hEq : ∀ q : ℚ, f (Real.toNNReal (q : ℝ)) = g (Real.toNNReal (q : ℝ))) :
    f = g := by sorry
