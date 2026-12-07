-- Prove2me | Theorems.hex_83.hex_14.Thm_Kyprianou_Ch10_Bridges_finite_clock_from_lower_stopped_density
-- name    : Kyprianou.Ch10.Bridges.finite_clock_from_lower_stopped_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:32:17.50497+00:00
-- url     : https://prove2.me/theorems/831422ee-44a4-5f1b-8a90-5efbd3768a74
-- title:
--   Lower bounds from stopped densities force finite conditioned clock
-- statement:
--   The density has all of its unit mass on the exhausted event. Any measure dominating those restricted densities assigns probability one to it.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.finite_clock_from_lower_stopped_density    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Ω → ℝ≥0∞) (hMass : (∫⁻ w, D w ∂P) = 1)
    (S : ℕ → Set Ω) (hSm : ∀ n, MeasurableSet (S n)) (hSo : Monotone S)
    (hZero : ∀ᵐ w ∂P.restrict (⋃ n, S n)ᶜ, D w = 0)
    (hSlice : ∀ n, (∫⁻ w in S n, D w ∂P) ≤ Q (S n)) :
    ∀ᵐ w ∂Q, w ∈ ⋃ n, S n := by sorry
