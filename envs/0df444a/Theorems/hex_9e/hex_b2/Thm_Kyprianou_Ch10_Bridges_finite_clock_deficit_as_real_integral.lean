-- Prove2me | Theorems.hex_9e.hex_b2.Thm_Kyprianou_Ch10_Bridges_finite_clock_deficit_as_real_integral
-- name    : Kyprianou.Ch10.Bridges.finite_clock_deficit_as_real_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:22:08.439038+00:00
-- url     : https://prove2.me/theorems/9eb268cb-b94c-5dd0-a133-5d890a955b7d
-- title:
--   A finite clock Laplace deficit is the integral of its real complement
-- statement:
--   An exponential kernel is between zero and one. Apply the nonnegative integral subtraction identity, then identify the resulting bounded complement with its real integral.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.finite_clock_deficit_as_real_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Time) (hZ : Measurable Z) (q : Time) :
    1 - (∫⁻ w, expNegMass q (Z w : Mass) ∂μ) =
      ENNReal.ofReal (∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂μ) := by sorry
