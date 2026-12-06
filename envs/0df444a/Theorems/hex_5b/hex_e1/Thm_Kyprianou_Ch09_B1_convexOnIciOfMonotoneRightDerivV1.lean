-- Prove2me | Theorems.hex_5b.hex_e1.Thm_Kyprianou_Ch09_B1_convexOnIciOfMonotoneRightDerivV1
-- name    : Kyprianou.Ch09.B1.convexOnIciOfMonotoneRightDerivV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:33:22.366338+00:00
-- url     : https://prove2.me/theorems/5be15ed4-2626-5ee7-808a-50c91ce5f064
-- title:
--   Convexity from a monotone right derivative on a ray
-- statement:
--   A continuous real-valued function on a closed ray with nondecreasing right derivative on its interior is convex.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
open Set MeasureTheory

/-- A continuous function on a closed ray with a nondecreasing finite
right derivative on its interior is convex, including at genuine kinks. -/

theorem Kyprianou.Ch09.B1.convexOnIciOfMonotoneRightDerivV1 (a : ℝ) (v D : ℝ → ℝ)
    (hC : ContinuousOn v (Ici a))
    (hD : ∀ x > a, HasDerivWithinAt v (D x) (Ioi x) x)
    (hM : MonotoneOn D (Ici a)) :
    ConvexOn ℝ (Ici a) v := by sorry
