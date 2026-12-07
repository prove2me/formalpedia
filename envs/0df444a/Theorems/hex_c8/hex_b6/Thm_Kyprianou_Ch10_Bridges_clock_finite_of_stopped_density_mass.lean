-- Prove2me | Theorems.hex_c8.hex_b6.Thm_Kyprianou_Ch10_Bridges_clock_finite_of_stopped_density_mass
-- name    : Kyprianou.Ch10.Bridges.clock_finite_of_stopped_density_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T19:27:08.952871+00:00
-- url     : https://prove2.me/theorems/c8b65216-7484-5e0d-aed4-5dbbb4b7283b
-- title:
--   Unit density mass forces finite clock under the tilted measure
-- statement:
--   Increasing stopped slices recover the tilted mass; the density vanishes off their union and its total mass is one.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.clock_finite_of_stopped_density_mass
    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Ω → ℝ≥0∞) (hD : Measurable D) (hMass : (∫⁻ w, D w ∂P) = 1)
    (S : ℕ → Set Ω) (hSm : ∀ n, MeasurableSet (S n)) (hSo : Monotone S)
    (hZero : ∀ᵐ w ∂P.restrict (⋃ n, S n)ᶜ, D w = 0)
    (hSlice : ∀ n, Q (S n) = ∫⁻ w in S n, D w ∂P) :
    ∀ᵐ w ∂Q, w ∈ ⋃ n, S n := by sorry
