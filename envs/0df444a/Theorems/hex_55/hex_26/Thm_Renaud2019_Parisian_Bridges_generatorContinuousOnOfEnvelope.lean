-- Prove2me | Theorems.hex_55.hex_26.Thm_Renaud2019_Parisian_Bridges_generatorContinuousOnOfEnvelope
-- name    : Renaud2019.Parisian.Bridges.generatorContinuousOnOfEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:48:09.351301+00:00
-- url     : https://prove2.me/theorems/5526d437-85de-5b76-94ae-5203af05853c
-- title:
--   Generator continuous on of envelope
-- statement:
--   The generator continuous on of envelope step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.generatorContinuousOnOfEnvelope {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g : ℝ → ℝ)
    (S : Set ℝ) (hg : Continuous g) (hd : ContinuousOn (deriv g) S)
    (hσ : ContinuousOn (fun y => L.σ^2/2*iteratedDeriv 2 g y) S)
    (M : ℝ → ℝ) (hM : IntegrableOn M (Iio (0:ℝ)) L.ν)
    (hB : ∀ y ∈ S, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ M z) :
    ContinuousOn (L.generator g) S := by sorry
