-- Prove2me | Theorems.hex_6e.hex_56.Thm_Kyprianou_Ch10_Exercise102Repair_open_closed_clock_supremum_product_ae
-- name    : Kyprianou.Ch10.Exercise102Repair.open_closed_clock_supremum_product_ae
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:30:40.00516+00:00
-- url     : https://prove2.me/theorems/6e5633dd-46e7-5af0-9a8c-5ac006850a87
-- title:
--   The independent exponential clock sees equal open and closed running suprema
-- statement:
--   Closed suprema are monotone in time, so each path has at most countably many exceptional positive times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.open_closed_clock_supremum_product_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (q : ℝ) (hq : 0 < q)
    (g : ℝ≥0 → Ω → ℝ≥0∞)
    (hOpen : Measurable (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iio p.2.toNNReal)))
    (hClosed : Measurable (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iic p.2.toNNReal))) :
    (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iio p.2.toNNReal)) =ᵐ[P.prod (expMeasure q)]
      (fun p : Ω × ℝ => sSup ((fun s => g s p.1) '' Iic p.2.toNNReal)) := by sorry
