-- Prove2me | Theorems.hex_c4.hex_22.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJumpProduct
-- name    : Noba2018.Periodic.Bridges.scalePrimitiveWeightedJumpProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:40:16.627344+00:00
-- url     : https://prove2.me/theorems/c422c41c-8a70-518e-bb61-03d47d9de8e3
-- title:
--   Weighted product jump integrability for a scale primitive
-- statement:
--   Use the exact fixed-mark Laplace transform and the compensated jump bound, with sign chosen separately for each mark.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e2.hex_49.Thm_Noba2018_Periodic_Bridges_integrableProductOfSignedSections
import Theorems.hex_f3.hex_51.Thm_Noba2018_Periodic_Bridges_causalGeneratorLaplaceFibre
import Theorems.hex_d6.hex_de.Thm_Noba2018_Periodic_Bridges_scalePrimitiveJumpSign
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scalePrimitiveWeightedJumpProduct {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (θ : ℝ) (hθ : 0 ≤ θ)
    (A : ℝ → ℝ) (hAm : Monotone A) (hAn : ∀ x, 0 ≤ A x)
    (hU0 : ∀ x < 0, Wbar A x = 0) (hUnn : ∀ x, 0 ≤ Wbar A x)
    (hD : ∀ x > 0, deriv (Wbar A) x = A x) :
    let U := Wbar A
    let E (x : ℝ) := Real.exp (-(θ*x))
    let J := SpectrallyNegativeLevy.generatorIntegrand U
    let K (p : ℝ × ℝ) := E p.1*J p.1 p.2
    let Z := ∫ x in Ioi (0 : ℝ), E x*U x
    let B (y : ℝ) := Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y
    IntegrableOn (fun x => E x*U x) (Ioi 0) →
    IntegrableOn (fun x => E x*deriv U x) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z →
    Integrable K ((volume.restrict (Ioi 0)).prod (L.ν.restrict (Iio 0))) ∧
    (∀ᵐ y ∂L.ν.restrict (Iio 0), (∫ x in Ioi (0 : ℝ), K (x,y)) = Z*B y) := by sorry
