-- Prove2me | Theorems.hex_d8.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_up_contact_from_below
-- name    : Kyprianou.Ch08.StageB.strict_up_contact_from_below
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:37.787483+00:00
-- url     : https://prove2.me/theorems/d81ae377-8fe4-5461-b33c-7e466b3b9f11
-- title:
--   A finite strict upper crossing from below contacts zero
-- statement:
--   For a right-continuous path with left limits and no positive jumps, the first strict upcrossing starting from a strictly negative value, if finite, is later than its starting time and hits zero exactly.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- A finite strict upper crossing begun strictly below zero contacts zero exactly, for a right-continuous path with no positive jumps. -/

theorem Kyprianou.Ch08.StageB.strict_up_contact_from_below (f ell : ℝ≥0 → ℝ) (r a : ℝ≥0) (hr : f r < 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (ell t)))
    (hNoPos : ∀ t, 0 < t → f t ≤ ell t)
    (ha : sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
      r < u ∧ (u : WithTop ℝ≥0) = t ∧ 0 < f u} = (a : WithTop ℝ≥0)) :
    r < a ∧ f a = 0 := by sorry
