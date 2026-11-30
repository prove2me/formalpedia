-- Prove2me | Theorems.hex_5c.hex_92.Thm_AvramDividend_Classical_avram_p4_f11_original_interior_physical_stopped_ito_meyer_martingale
-- name    : AvramDividend.Classical.avram_p4_f11_original_interior_physical_stopped_ito_meyer_martingale
-- status  : Open
-- author  : @WillR
-- created : 2026-11-23T09:05:59.310096+00:00
-- url     : https://prove2.me/theorems/5c92237d-d818-47a0-bb27-0901d08abe3c
-- title:
--   Physical Levy Gaussian plus compensated-jump stopped Ito-Meyer mean-zero martingale and exact generator residual
-- statement:
--   For the original mixed Gaussian and negative-jump Levy surplus, true upper/lower first exit and finite positive n, construct the physical discounted Ito-Meyer martingale error M with zero expected value and integrable signed generator residual R, maintaining the actual stopped terminal pathwise upper bound by w(1)+M+R. This is the genuine stochastic source required for the Dynkin expectation estimate and cannot be replaced by an assumed expected budget.
-- source:
--   Actual original positive-horizon Avram Dynkin source 8a4e7f86 and Proved original stopped payoff L1 4e42cb37; no model change.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_e8.hex_e4.Def_AvramDividend_Classical_TwoSidedExitCorrected
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p4_f11_original_interior_physical_stopped_ito_meyer_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0)
    (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (hTop : C = ⊤) :
    ∀ (b : ℝ) (n : ℕ), 1 < b → 0 < n →
      let τ : Ω → ℝ≥0∞ := fun ω =>
        min (twoSidedExitUpTimeCorrected X (b - 1) ω)
          (min (twoSidedExitDownTimeCorrected X (-1) ω) (n : ℝ≥0∞))
      ∃ (R M : Ω → ℝ),
        Integrable R P ∧ Integrable M P ∧
        (∀ ω : Ω, R ω =
          (∫ s : ℝ in Icc (0 : ℝ) (n : ℝ),
            if ENNReal.ofReal s < τ ω ∧
              0 < 1 + X.X (Real.toNNReal s) ω ∧
              ENNReal.ofReal (1 + X.X (Real.toNNReal s) ω) < C then
              Real.exp (-(q * s)) *
                (X.generator w (1 + X.X (Real.toNNReal s) ω) -
                  q * w (1 + X.X (Real.toNNReal s) ω))
            else 0)) ∧
        (∫ ω, M ω ∂P) = 0 ∧
        (∀ᵐ ω ∂P,
          Real.exp (-(q * ENNReal.toReal (τ ω))) *
            w (1 + X.X (ENNReal.toNNReal (τ ω)) ω) ≤
          w 1 + M ω + R ω) := by sorry
