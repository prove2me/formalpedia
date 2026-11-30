-- Prove2me | Theorems.hex_d7.hex_1b.Thm_AvramDividend_Classical_avram_limit2_bv_signed_hjb_to_real_perpetual_L1_eq
-- name    : AvramDividend.Classical.avram_limit2_bv_signed_hjb_to_real_perpetual_L1_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T08:03:58.411281+00:00
-- url     : https://prove2.me/theorems/d71bc308-a748-486a-8050-a04d7540518a
-- title:
--   Original BV signed HJB budget gives genuine real perpetual Stieltjes L1 and exact dividendValue identity
-- statement:
--   Under original bounded-variation HJB and exact positive real-horizon signed closed stopped cash-plus-terminal budgets, the gradient lower bound follows from the HJB max identity. The Proved LIMIT-1 BV direct postpayment source bridge bounds the full expected dividendValue by a finite real ofReal(w x), so this ENNReal value is strictly below top. Proved original perpetual signed Stieltjes finite-value theorem then gives integrability of the original untruncated real payout over the true ruin-time paymentTimes and exact equality between dividendValue and the ENNReal.ofReal of that real expected payout. Initial and terminal atoms are preserved; neither terminal vanishing nor equality-in-law is required.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_c1.hex_ae.Thm_AvramDividend_Classical_avram_limit1_bv_direct_postpayment_terminal_to_dividendValue
import Theorems.hex_98.hex_06.Thm_AvramDividend_Classical_avram_wave7_03_original_perpetual_signed_stieltjes_L1_and_exact_outer_mean_of_finite

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem AvramDividend.Classical.avram_limit2_bv_signed_hjb_to_real_perpetual_L1_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hBudget : ∀ (T : ℝ) (hT : 0 ≤ T), 0 < T →
      let S : ℝ≥0 := ⟨T, hT⟩
      let Term : Ω → ℝ := fun ω =>
        if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (x + X.X S ω - rightLimit D S ω)
        else 0
      (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)).toReal ∂P) +
        (∫ ω, Term ω ∂P) ≤ w x) :
    Integrable (fun ω : Ω =>
      ∫ t in paymentTimes (ruinTime X x D ω),
        Real.exp (-(q * t)) ∂(dividendMeasure D ω)) P ∧
    dividendValue X q x D =
      ENNReal.ofReal
        (∫ ω, (∫ t in paymentTimes (ruinTime X x D ω),
          Real.exp (-(q * t)) ∂(dividendMeasure D ω)) ∂P) := by sorry
