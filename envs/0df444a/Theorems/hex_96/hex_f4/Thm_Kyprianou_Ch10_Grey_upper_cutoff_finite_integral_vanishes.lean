-- Prove2me | Theorems.hex_96.hex_f4.Thm_Kyprianou_Ch10_Grey_upper_cutoff_finite_integral_vanishes
-- name    : Kyprianou.Ch10.Grey.upper_cutoff_finite_integral_vanishes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:47:55.566346+00:00
-- url     : https://prove2.me/theorems/96f4a1e4-7ade-5fef-b0b2-30fd61330c56
-- title:
--   The integrable nonnegative initial interval contribution vanishes as the upper cutoff tends to zero
-- statement:
--   Apply dominated convergence on one fixed interval of finite integral and use equality for nearby cutoffs.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem Kyprianou.Ch10.Grey.upper_cutoff_finite_integral_vanishes (F : ℝ → ℝ≥0∞) (hF : Measurable F) (ε : ℝ) (hε : 0 < ε)
    (hI : (∫⁻ s in Ioc (0 : ℝ) ε, F s ∂volume) < ⊤) :
    Tendsto (fun a : ℝ => ∫⁻ s in Ioc (0 : ℝ) a, F s ∂volume) (nhds 0) (nhds 0) := by sorry
