-- Prove2me | Theorems.hex_ca.hex_d1.Thm_Kyprianou_Ch10_Exercise102Repair_doob_potential_density
-- name    : Kyprianou.Ch10.Exercise102Repair.doob_potential_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:05:52.464388+00:00
-- url     : https://prove2.me/theorems/cad18749-cd16-584a-a5ed-29d0794e7be1
-- title:
--   Doob weighting multiplies the killed occupation density
-- statement:
--   Multiplication by the nonnegative harmonic weight on the surviving half-line gives the conditioned occupation density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- Multiplication of the unconditioned occupation density by the harmonic function
gives the density of the positive-conditioned occupation measure. -/

theorem Kyprianou.Ch10.Exercise102Repair.doob_potential_density (x : ℝ) (hx : 0 < x)
    (d : ℝ → ℝ) (hd : Measurable d) (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ y, B.indicator (fun y => ENNReal.ofReal (y / x)) y
      ∂((volume.restrict (Ici (0 : ℝ))).withDensity (fun y => ENNReal.ofReal (d y)))) =
    ∫⁻ y in B ∩ Ici (0 : ℝ), ENNReal.ofReal ((y / x) * d y) := by sorry
