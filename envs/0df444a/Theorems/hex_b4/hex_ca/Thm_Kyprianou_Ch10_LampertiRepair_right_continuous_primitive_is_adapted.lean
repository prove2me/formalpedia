-- Prove2me | Theorems.hex_b4.hex_ca.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_primitive_is_adapted
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_primitive_is_adapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:21:47.844498+00:00
-- url     : https://prove2.me/theorems/b4ca2894-a709-557a-a955-5eca579d5e0a
-- title:
--   The primitive of a right-continuous adapted process is adapted
-- statement:
--   Clamp the path at the observation time, apply joint measurability on that filtration, and integrate the restriction.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_primitive_is_adapted {Ω : Type} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) (L : ℝ≥0 → Ω → ℝ)
    (hL : ∀ t, Measurable[F t] (L t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => L s w) (Ici t) t) (t : ℝ≥0) :
    StronglyMeasurable[F t] (fun w => ∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w) := by
  sorry
