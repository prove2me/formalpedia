-- Prove2me | Theorems.hex_ba.hex_c4.Thm_Noba2018_Periodic_pickFiniteWeightedMeasure
-- name    : Noba2018.Periodic.pickFiniteWeightedMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:41:48.947243+00:00
-- url     : https://prove2.me/theorems/bac4513a-42e5-5452-88db-6510ccb95944
-- title:
--   Pick finite weighted measure
-- statement:
--   Weight the Bernstein measure to obtain finite mass without altering the rational integral representation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Absorb the integrable rational weight into a finite measure. The resulting
kernel has uniformly bounded mass on compact subsets of its slit domain. -/

theorem Noba2018.Periodic.pickFiniteWeightedMeasure (η : Measure ℝ) (hη : ∀ᵐ t ∂η, 0 < t)
    (a s₀ : ℝ) (ha : 0 < a) (hs : 1 ≤ s₀)
    (hI : Integrable (fun t => s₀/(t*(s₀+t)*(a+t))) η) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, 0 < t) ∧
      ∀ s > 0, (∫ t, s*(1+t)/(s+t) ∂μ) = ∫ t, s/(t*(s+t)*(a+t)) ∂η := by sorry
