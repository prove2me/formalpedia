-- Prove2me | Theorems.hex_9f.hex_30.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLaplaceAssembly
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorLaplaceAssembly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:57:49.992503+00:00
-- url     : https://prove2.me/theorems/9f30835e-b6cb-5e81-8264-f6d2e2c554ab
-- title:
--   Unilateral Laplace transform of an actual discounted generator
-- statement:
--   Combine derivative moments and the fixed-sign product jump integral by Fubini, using the exact Lévy exponent.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorLaplaceAssembly {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) [SFinite L.ν]
    (q θ : ℝ) (U : ℝ → ℝ) :
    let E (x : ℝ) := Real.exp (-(θ*x))
    let J := SpectrallyNegativeLevy.generatorIntegrand U
    let K (p : ℝ × ℝ) := E p.1*J p.1 p.2
    let Z := ∫ x in Ioi (0 : ℝ), E x*U x
    let B (y : ℝ) := Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y
    IntegrableOn (fun x => E x*U x) (Ioi 0) →
    IntegrableOn (fun x => E x*deriv U x) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z →
    IntegrableOn (fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x)) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x*(L.σ^2/2*iteratedDeriv 2 U x)) = (L.σ^2/2)*θ^2*Z →
    Integrable K ((volume.restrict (Ioi 0)).prod (L.ν.restrict (Iio 0))) →
    (∀ᵐ y ∂L.ν.restrict (Iio 0), (∫ x in Ioi (0 : ℝ), K (x,y)) = Z*B y) →
    IntegrableOn (fun x => E x*discountedGenerator L q U x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*discountedGenerator L q U x) = (L.ψ θ-q)*Z := by sorry
