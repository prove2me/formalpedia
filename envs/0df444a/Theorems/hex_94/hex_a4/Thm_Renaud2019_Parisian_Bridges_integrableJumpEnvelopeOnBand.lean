-- Prove2me | Theorems.hex_94.hex_a4.Thm_Renaud2019_Parisian_Bridges_integrableJumpEnvelopeOnBand
-- name    : Renaud2019.Parisian.Bridges.integrableJumpEnvelopeOnBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:53:11.332536+00:00
-- url     : https://prove2.me/theorems/94a40ff1-07fe-5359-b7c5-37b62547108e
-- title:
--   Integrable jump envelope on band
-- statement:
--   The integrable jump envelope on band step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_0f.hex_41.Thm_Renaud2019_Parisian_Bridges_localGeneratorPowerEnvelope
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.integrableJumpEnvelopeOnBand {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (g : ℝ → ℝ)
    (l u δ N : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hN : 0 ≤ N)
    (hD : ∀ y ∈ Icc (l-δ) u, DifferentiableAt ℝ g y)
    (hd : ContinuousOn (deriv g) (Icc (l-δ) u))
    (hDD : ¬ L.BoundedVariation → ∀ y ∈ Icc (l-δ) u, DifferentiableAt ℝ (deriv g) y)
    (hdd : ¬ L.BoundedVariation → ContinuousOn (deriv (deriv g)) (Icc (l-δ) u))
    (hB : ∀ y ≤ u, ‖g y‖ ≤ N) :
    ∃ B : ℝ → ℝ, Measurable B ∧ IntegrableOn B (Iio (0:ℝ)) L.ν ∧
      ∀ y ∈ Icc l u, ∀ z < 0, ‖SpectrallyNegativeLevy.generatorIntegrand g y z‖ ≤ B z := by sorry
