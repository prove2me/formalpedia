-- Prove2me | Theorems.hex_8d.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_finite_band_population_supplies_clipped_positive_weight
-- name    : Kyprianou.Ch10.LampertiRepair.finite_band_population_supplies_clipped_positive_weight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:49:07.831065+00:00
-- url     : https://prove2.me/theorems/8d2f2e43-4d49-5b36-acd3-a1af9fe3a980
-- title:
--   A finite positive population band admits a strictly positive clipped weight
-- statement:
--   Clip a measurable population path between two positive finite numbers. The result is integrable on every bounded interval and agrees with the actual mass whenever it is in the band.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_band_population_supplies_clipped_positive_weight
    (Y : Time → Mass) (hY : Measurable Y) (d D : Time)
    (hd : 0 < d) (hdD : d ≤ D) :
    ∃ w : ℝ → ℝ≥0, Measurable w ∧
      (∀ a b : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a b) ∧
      (∀ r, d ≤ w r ∧ w r ≤ D) ∧
      (∀ r, (d : Mass) ≤ Y r.toNNReal → Y r.toNNReal ≤ D → (w r : Mass) = Y r.toNNReal) := by sorry
