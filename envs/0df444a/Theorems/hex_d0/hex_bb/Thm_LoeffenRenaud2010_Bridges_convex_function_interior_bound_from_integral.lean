-- Prove2me | Theorems.hex_d0.hex_bb.Thm_LoeffenRenaud2010_Bridges_convex_function_interior_bound_from_integral
-- name    : LoeffenRenaud2010.Bridges.convex_function_interior_bound_from_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:40:37.676486+00:00
-- url     : https://prove2.me/theorems/d0bbc01b-9ec4-5308-9241-9b0605940985
-- title:
--   An integral bound controls a nonnegative convex function on an interior interval
-- statement:
--   Average over a symmetric interval around an interior point and apply Jensen’s inequality.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory Filter
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.convex_function_interior_bound_from_integral (g : ℝ → ℝ) (a b x r : ℝ)
    (hr : 0 < r) (ha : a ≤ x-r) (hb : x+r ≤ b)
    (hcv : ConvexOn ℝ (Icc a b) g) (hc : ContinuousOn g (Icc a b))
    (hpos : ∀ y ∈ Icc a b, 0 ≤ g y) :
    (2*r)*g x ≤ ∫ y in Icc a b, g y := by
  sorry
