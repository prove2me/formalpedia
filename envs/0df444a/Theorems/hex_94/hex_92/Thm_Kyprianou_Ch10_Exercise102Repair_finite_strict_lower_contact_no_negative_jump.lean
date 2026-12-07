-- Prove2me | Theorems.hex_94.hex_92.Thm_Kyprianou_Ch10_Exercise102Repair_finite_strict_lower_contact_no_negative_jump
-- name    : Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_contact_no_negative_jump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:00:51.296483+00:00
-- url     : https://prove2.me/theorems/94922924-0f98-54af-8541-3588ca463837
-- title:
--   A finite strict lower exit contacts its exact threshold without negative jumps
-- statement:
--   The right limit is at most the threshold, while the left limit and the absence of a negative jump give the opposite bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_contact_no_negative_jump (f l : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (nhds (l t)))
    (hJump : ∀ t, 0 < t → l t ≤ f t)
    (b : ℝ) (hStart : b < f 0)
    (hFin : sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b} ≠ ⊤) :
    f (sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b}).toNNReal = b := by sorry
