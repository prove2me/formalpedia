-- Prove2me | Theorems.hex_9d.hex_ee.Thm_Noba2018_Periodic_pickReductionFromBernstein
-- name    : Noba2018.Periodic.pickReductionFromBernstein
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:47:40.650752+00:00
-- url     : https://prove2.me/theorems/9dee3b8d-b5f1-5374-ab26-e64354b0aff0
-- title:
--   Pick reduction from bernstein
-- statement:
--   Transfer the compensated Bernstein transform to the exact Lévy exponent divided difference.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_df.hex_17.Thm_Noba2018_Periodic_levyDensityExponentReduced
import Theorems.hex_57.hex_28.Thm_Noba2018_Periodic_bernsteinCompensatedTransform
import Theorems.hex_ba.hex_c4.Thm_Noba2018_Periodic_pickFiniteWeightedMeasure

open Noba2018.Periodic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The actual positive-root Lévy divided difference equals the finite
weighted Bernstein Pick quotient, with the original drift already cancelled. -/

theorem Noba2018.Periodic.pickReductionFromBernstein {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (π : ℝ → ℝ) (hπ : KLP2012.LevyDensity L π)
    (η : Measure ℝ) [SFinite η] (hη : ∀ᵐ t ∂η, 0 < t)
    (hI : ∀ j > 0, Integrable (fun t : ℝ => Real.exp (-j*t)) η)
    (hRep : ∀ j > 0, π j = ∫ t, Real.exp (-j*t) ∂η)
    (a : ℝ) (ha : 0 < a) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, 0 < t) ∧
      ∀ s > 0, s ≠ a → (L.ψ s-L.ψ a)/(s-a) =
        L.ψ a/a+(L.σ^2/2)*s+∫ t, s*(1+t)/(s+t) ∂μ := by sorry
