-- Prove2me | Theorems.hex_5a.hex_df.Thm_Kyprianou_Ch10_Grey_concave_average_on_positive
-- name    : Kyprianou.Ch10.Grey.concave_average_on_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:11:24.725399+00:00
-- url     : https://prove2.me/theorems/5adf2777-352b-5c02-9804-f41a6d8ffefd
-- title:
--   Time averaging preserves spatial concavity
-- statement:
--   Integrate the pointwise concavity inequality on the unit time interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.concave_average_on_positive
    (F : ℝ → ℝ → ℝ)
    (hTime : ∀ q > 0, Continuous (F q))
    (hConc : ∀ s ∈ Icc (0:ℝ) 1, ConcaveOn ℝ (Ioi 0) (fun q => F q s)) :
    ConcaveOn ℝ (Ioi 0) (fun q => ∫ s in (0:ℝ)..1, F q s) := by sorry
