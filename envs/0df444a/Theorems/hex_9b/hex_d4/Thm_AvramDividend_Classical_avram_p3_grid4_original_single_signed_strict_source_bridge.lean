-- Prove2me | Theorems.hex_9b.hex_d4.Thm_AvramDividend_Classical_avram_p3_grid4_original_single_signed_strict_source_bridge
-- name    : AvramDividend.Classical.avram_p3_grid4_original_single_signed_strict_source_bridge
-- status  : Open
-- author  : @WillR
-- created : 2026-11-06T00:01:34.473003+00:00
-- url     : https://prove2.me/theorems/9bd41781-d81e-49e0-bf56-bd42600072e2
-- title:
--   Original bounded-variation strict stopped cash controlled by one genuinely compensated signed Lévy/HJB witness
-- statement:
--   An independent original-source reduction to the signed one-witness bounded-variation verification identity. For exactly the canonical Standing, BV, HJB, cap, time-zero and secant hypotheses, produce an L1 random variable Z from the genuine original Lévy jump compensation and stopped discounted C1/HJB terms, with E[Z]<=0 and the precise strict stopped dividendMeasure payoff plus surviving pre-rightpayment terminal bounded pathwise by w(x)+Z. This Open task retains the full missing physical source/compensator proof obligation; no descendant (7bb152c2, 9cd69d89) or canonical result is a premise. The Proved single-signed-to-Fatou certificate 71ab1ae6 closes the canonical goal once this explicit original source certificate is proved. This is an alternate parallel route to the existing triple-mesh source child db6a3111.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p3_grid4_original_single_signed_strict_source_bridge
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω -
            (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) (hTpos : 0 < T) :
    ∃ Z : Ω → ℝ,
      Integrable Z P ∧ (∫ ω, Z ω ∂P) ≤ 0 ∧
      (∀ᵐ ω ∂P,
        let S : ℝ≥0 := ⟨T, hT⟩
        (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio T,
          ENNReal.ofReal (Real.exp (-(q * t)))
            ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0) ≤ w x + Z ω) := by sorry
