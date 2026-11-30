-- Prove2me | Theorems.hex_a2.hex_79.Thm_AvramDividend_Classical_avram_p3_bv_strict_HJB_to_signed_full
-- name    : AvramDividend.Classical.avram_p3_bv_strict_HJB_to_signed_full
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T15:32:44.525756+00:00
-- url     : https://prove2.me/theorems/a2794d96-6c12-432e-92a3-4b539130af5f
-- title:
--   Original BV full signed stopped HJB budget from strict source expected bound alone
-- statement:
--   For the original BV controlled process, the complete strictly positive-horizon signed HJB budget for full discounted Stieltjes dividend cash and the post-rightpayment surviving terminal follows from the strictly smaller original prebudget expectation inequality. Strict cash-plus-pre-rightpayment terminal integrability is supplied unconditionally by the already Proved original prebudget L1 theorem 78fa7075. All horizon and time-zero atoms are handled by the separately Proved exact closed-horizon correction in the imported intermediate theorem. This is a source-exact endpoint assembly theorem; the strict expected inequality is an explicit unresolved stochastic premise.
-- source:
--   Proved original strict prebudget L1 78fa7075-2712-494f-a233-a4de325f68fd and the accepted strict-to-closed signed expected bridge fbc96f8e-b743-485c-9e86-76d839f91042 (import only after its authoritative Proved verdict).

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_78.hex_fa.Thm_AvramDividend_Classical_avram_p3_bv_original_prebudget_L1
import Theorems.hex_fb.hex_c9.Thm_AvramDividend_Classical_avram_p3_bv_strict_to_closed_signed_expected
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p3_bv_strict_HJB_to_signed_full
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
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω -
            (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 ≤ T) (hTpos : 0 < T) :
    let S : ℝ≥0 := ⟨T, hT⟩
    ((∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio T,
      ENNReal.ofReal (Real.exp (-(q * t)))
        ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω)
      else 0) ∂P) ≤ w x) →
    (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t)))
        ∂(dividendMeasure D ω)).toReal ∂P) +
    (∫ ω, if (S : ℝ≥0∞) < ruinTime X x D ω then
      Real.exp (-(q * T)) *
        w (x + X.X S ω - rightLimit D S ω)
      else 0 ∂P) ≤ w x := by sorry
