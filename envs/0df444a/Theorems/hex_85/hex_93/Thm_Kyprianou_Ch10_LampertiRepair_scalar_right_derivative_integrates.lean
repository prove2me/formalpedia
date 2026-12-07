-- Prove2me | Theorems.hex_85.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_scalar_right_derivative_integrates
-- name    : Kyprianou.Ch10.LampertiRepair.scalar_right_derivative_integrates
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:17:53.67452+00:00
-- url     : https://prove2.me/theorems/8593157a-03e9-50b0-b21e-cc67a1e5a9fb
-- title:
--   A continuous real function integrates its right-continuous right derivative
-- statement:
--   Apply a right-sided fundamental theorem to the running integral, then subtract and use a zero right derivative.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology

theorem Kyprianou.Ch10.LampertiRepair.scalar_right_derivative_integrates
    (F G : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (hGmeas : StronglyMeasurable G)
    (hGint : ∀ t ∈ Icc a b, IntervalIntegrable G volume a t)
    (hGright : ∀ t ∈ Ico a b, ContinuousWithinAt G (Ici t) t)
    (hDer : ∀ t ∈ Ico a b, HasDerivWithinAt F (G t) (Ici t) t) :
    F b - F a = ∫ s in a..b, G s := by sorry
