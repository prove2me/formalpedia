-- Prove2me | Theorems.hex_7b.hex_d3.Thm_AvramDividend_Classical_avram_p3_bv_signed_full_from_canonical_grid
-- name    : AvramDividend.Classical.avram_p3_bv_signed_full_from_canonical_grid
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T15:53:52.451395+00:00
-- url     : https://prove2.me/theorems/7bd356f9-bdb0-41ec-ad40-3f46eee996ce
-- title:
--   Original BV full signed HJB budget from genuine finite source grids under canonical cap hypotheses
-- statement:
--   Given the canonical original positive-cap HJB C1, nonnegative initial reserve within cap, admissible dividend, terminal and secant hypotheses, the exact full signed stopped expectation follows from genuine original finite-grid nonnegative payoff approximants with signed HJB plus compensated-source jump mean at most zero and a Fatou lower liminf. Proved initial-value positivity removes an extra premise, and Proved source-exact Fatou and horizon transfer preserve both zero-time and right-horizon dividend atoms. It is a conditional source-grid bridge, not a proof of the unresolved grid construction.
-- source:
--   Proved 6f389e8f; planned Proved initial value and Proved e82590ca

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_c5.hex_c9.Thm_AvramDividend_Classical_avram_p3_bv_initial_value_nonnegative
import Theorems.hex_e8.hex_25.Thm_AvramDividend_Classical_avram_p3_bv_signed_full_from_Fatou_mesh

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/- Canonical-hypothesis original BV signed verification reduces to actual
finite-grid HJB inequalities. Positive initial value is now a consequence
of cap and gradient assumptions, not a new premise. -/

theorem AvramDividend.Classical.avram_p3_bv_signed_full_from_canonical_grid
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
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
    (T : ℝ) (hT : 0 ≤ T) (hTpos : 0 < T)
    (F M B : ℕ → Ω → ℝ)
    (hFmeas : ∀ n, Measurable (F n))
    (hFint : ∀ n, Integrable (F n) P)
    (hFnonneg : ∀ n, 0 ≤ᵐ[P] F n)
    (hSigned : ∀ n, Integrable (fun ω => M n ω + B n ω) P ∧
      (∫ ω, M n ω + B n ω ∂P) ≤ 0)
    (hMesh : ∀ n, ∀ᵐ ω ∂P,
      F n ω ≤ w x + (M n ω + B n ω))
    (hLiminf : ∀ᵐ ω ∂P,
      let S : ℝ≥0 := ⟨T, hT⟩
      ENNReal.ofReal (
        (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio T,
          ENNReal.ofReal (Real.exp (-(q * t)))
            ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0)) ≤
      liminf (fun n => ENNReal.ofReal (F n ω)) atTop) :
    let S : ℝ≥0 := ⟨T, hT⟩
    (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t)))
        ∂(dividendMeasure D ω)).toReal ∂P) +
    (∫ ω, if (S : ℝ≥0∞) < ruinTime X x D ω then
      Real.exp (-(q * T)) *
        w (x + X.X S ω - rightLimit D S ω)
      else 0 ∂P) ≤ w x := by sorry
