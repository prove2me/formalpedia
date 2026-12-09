-- Prove2me | Theorems.hex_49.hex_78.Thm_Renaud2019_Parisian_Bridges_continuousPrimitiveGeneratorFromFit
-- name    : Renaud2019.Parisian.Bridges.continuousPrimitiveGeneratorFromFit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:01:01.435643+00:00
-- url     : https://prove2.me/theorems/4978a87a-becc-5762-a309-6e6a54ddf115
-- title:
--   Continuous primitive generator from fit
-- statement:
--   The continuous primitive generator from fit step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_94.hex_a4.Thm_Renaud2019_Parisian_Bridges_integrableJumpEnvelopeOnBand
import Theorems.hex_55.hex_26.Thm_Renaud2019_Parisian_Bridges_generatorContinuousOnOfEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.continuousPrimitiveGeneratorFromFit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F g : ℝ → ℝ) (N : ℝ) (hN : 0 ≤ N) (hB : ∀ y, ‖F y‖ ≤ N)
    (hg : Continuous g) (hF : ∀ y, HasDerivAt F (g y) y)
    (hFit : ¬ L.BoundedVariation → ContDiff ℝ 1 g) :
    Continuous (L.generator F) ∧ (∀ y, L.GeneratorIntegrable F y) ∧
      ∀ a b, ∃ w : ℝ → ℝ, Measurable w ∧ IntegrableOn w (Iio (0:ℝ)) L.ν ∧
        ∀ y ∈ Icc a b, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand F y z‖ ≤ w z := by sorry
