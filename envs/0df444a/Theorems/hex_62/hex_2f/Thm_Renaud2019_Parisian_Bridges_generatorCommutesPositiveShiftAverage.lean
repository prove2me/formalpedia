-- Prove2me | Theorems.hex_62.hex_2f.Thm_Renaud2019_Parisian_Bridges_generatorCommutesPositiveShiftAverage
-- name    : Renaud2019.Parisian.Bridges.generatorCommutesPositiveShiftAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:55:53.872643+00:00
-- url     : https://prove2.me/theorems/622f4054-5f81-5053-8979-c0d7cc531f2e
-- title:
--   The Lévy generator commutes with positive spatial averaging
-- statement:
--   Derivative commutations handle the first and Gaussian derivatives; use signed Fubini under the integrable translated jump envelope to commute the jump term.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.generatorCommutesPositiveShiftAverage {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F ρ : ℝ → ℝ) (ε x : ℝ) :
    let V := (volume : Measure ℝ).restrict (Ioo 0 ε)
    let μ := L.ν.restrict (Iio (0:ℝ))
    let A (g : ℝ → ℝ) (y : ℝ) := ∫ t, ρ t*g (y+t) ∂V
    let J (g : ℝ → ℝ) (y z : ℝ) := SpectrallyNegativeLevy.generatorIntegrand g y z
    (∀ y, Integrable (fun t => ρ t*F (y+t)) V) →
    Integrable (fun t => ρ t*deriv F (x+t)) V →
    Integrable (fun t => ρ t*(L.σ^2/2*iteratedDeriv 2 F (x+t))) V →
    Integrable (fun z : ℝ × ℝ => ρ z.2*J F (x+z.2) z.1) (μ.prod V) →
    SFinite μ →
    deriv (A F) x = A (deriv F) x →
    L.σ^2/2*iteratedDeriv 2 (A F) x = A (fun y => L.σ^2/2*iteratedDeriv 2 F y) x →
    L.generator (A F) x = A (L.generator F) x := by sorry
