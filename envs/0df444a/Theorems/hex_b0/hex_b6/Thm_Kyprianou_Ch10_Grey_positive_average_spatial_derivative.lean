-- Prove2me | Theorems.hex_b0.hex_b6.Thm_Kyprianou_Ch10_Grey_positive_average_spatial_derivative
-- name    : Kyprianou.Ch10.Grey.positive_average_spatial_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:09:22.100478+00:00
-- url     : https://prove2.me/theorems/b0b69f83-a0ac-5224-944c-a1dca2c40fe7
-- title:
--   A positive spatial derivative survives averaging over a unit time interval
-- statement:
--   The time dependence of the derivatives is measurable as a limit of difference quotients. Differentiate under the integral using the local uniform derivative bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.positive_average_spatial_derivative
    (F D : ℝ → ℝ → ℝ)
    (hF : ∀ q > 0, Continuous (F q))
    (hD : ∀ q > 0, ∀ s, HasDerivAt (fun z => F z s) (D q s) q)
    (hpos : ∀ q > 0, ∀ s ∈ Icc (0:ℝ) 1, 0 < D q s)
    (hbound : ∀ a > 0, ∃ C : ℝ, ∀ q ∈ Ioo (a/2) (3*a/2),
      ∀ s ∈ Icc (0:ℝ) 1, ‖D q s‖ ≤ C)
    (a : ℝ) (ha : 0 < a) :
    ∃ d > 0, HasDerivAt (fun q => ∫ s in (0:ℝ)..1, F q s) d a := by sorry
