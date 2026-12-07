-- Prove2me | Theorems.hex_bc.hex_ef.Thm_Kyprianou_Ch10_Grey_continuous_path_crosses_strip_on_subinterval
-- name    : Kyprianou.Ch10.Grey.continuous_path_crosses_strip_on_subinterval
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:17:59.595566+00:00
-- url     : https://prove2.me/theorems/bcef8e3d-512e-543c-8601-bfc5495a2ff3
-- title:
--   A continuous path crosses a strip without leaving it on a subinterval
-- statement:
--   Take the first upper-edge hit and then the last lower-edge hit before it. The intermediate value theorem keeps the path in the strip between those times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
open Set
open scoped Topology

theorem Kyprianou.Ch10.Grey.continuous_path_crosses_strip_on_subinterval (f : ℝ → ℝ) {T a b : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (h₀ : f 0 ≤ a) (hab : a < b) (hT' : b ≤ f T) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ T ∧ f s = a ∧ f t = b ∧
      ∀ r ∈ Icc s t, f r ∈ Icc a b := by sorry
