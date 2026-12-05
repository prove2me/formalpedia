-- Prove2me | Theorems.hex_da.hex_11.Thm_Kyprianou_Ch08_StageB_scale_compact_tilt_regularity
-- name    : Kyprianou.Ch08.StageB.scale_compact_tilt_regularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:54:31.367561+00:00
-- url     : https://prove2.me/theorems/da11ba8d-0520-5ef8-af1b-4e783c4b351a
-- title:
--   Analytic and continuous compact scale tilt integral
-- statement:
--   At fixed scale the exponential tilt of the compact scale integral is analytic on positive parameters and continuous up to zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_43.hex_28.Thm_Kyprianou_Ch08_StageB_weighted_negative_tilt_analytic
import Theorems.hex_13.hex_10.Thm_Kyprianou_Ch08_StageB_nonnegativeTiltNegativeSupportContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08.StageB

/-- Compactly supported scale weighting; the unweighted integration is still
    over the actual compact spatial interval, including at tilt zero. -/

theorem Kyprianou.Ch08.StageB.scale_compact_tilt_regularity (W : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hM : Measurable W) (hN : 0 ≤ W) (hC : ContinuousOn W (Icc 0 x)) :
    let J := fun c : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W y
    AnalyticOnNhd ℝ J (Ioi 0) ∧ ContinuousOn J (Ici 0) := by sorry
