-- Prove2me | Theorems.hex_c3.hex_65.Thm_AvramDividend_Classical_avram_wave6_06_original_source_hjb_expected_budget_conditional_ito
-- name    : AvramDividend.Classical.avram_wave6_06_original_source_hjb_expected_budget_conditional_ito
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T20:32:11.267653+00:00
-- url     : https://prove2.me/theorems/c3658f01-c0c2-4760-977c-a7cebb95a7da
-- title:
--   Original source HJB finite-horizon expected terminal and complete dividends conditional on actual Ito-Meyer identity
-- statement:
--   For original SpectrallyNegativeLevy X and admissible D at positive cap, q>0, x in [0,C], source HJB (max{Gamma w-qw,1-w'}=0), w(0)>=0, w=0 below 0, w continuous on [0,infinity), BV C1/UBV C2 separately, and any bounded right-continuous filtration stopping time τ<=original ruin, derive real expected terminal-plus-dividend and dividend-only bounds and exact ENNReal source dividend expectation ≤w(x). Terminal W is post-right-payment before ruin and original riskProcess at ruin; Cash includes the full closed random-clock dividendMeasure. From the HJB max equation derive gradient≥1, then import the Proved source BV/UBV piecewise-terminal sign, bounded-clock cash finiteness, automatic L1 budget and inclusive ENNReal conversion. The one combined generator and Stieltjes correction nonpositive condition, centred integrable martingale, and same-source stopped chain equality remain EXPLICIT hypotheses awaiting actual stochastic Itô-Meyer assembly. This is final deterministic verification conditional on those exact missing source components, no hidden stochastic identity.
-- source:
--   Avram Palmowski Pistorius, Proposition 4(i), equations (5.11)-(5.13), source HJB equation (5.8) and corrected w(0)≥0; exact original stopped and dividend definitions; source Proved 9cf7c436, e1455beb, 1f065cfc and 89e68a17.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_9c.hex_f7.Thm_AvramDividend_Classical_avram_wave6_06_original_piecewise_terminal_nonnegative_bv_ubv
import Theorems.hex_1f.hex_06.Thm_AvramDividend_Classical_avram_wave6_06_original_cash_integrability_and_budget_from_ito
import Theorems.hex_e1.hex_45.Thm_AvramDividend_Classical_avram_wave6_06_original_bounded_clock_stieltjes_cash_ae_finite
import Theorems.hex_89.hex_e6.Thm_AvramDividend_Classical_avram_wave6_06_original_inclusive_random_clock_real_cash_budget_to_ennreal

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem AvramDividend.Classical.avram_wave6_06_original_source_hjb_expected_budget_conditional_ito
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hw_smooth :
      (¬ X.BoundedVariation →
        ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation →
        ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}))
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (hτBound : ∀ ω, τ ω ≤ T)
    (hτ : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (W Cash Term M G H : Ω → ℝ)
    (hW : ∀ ω, W ω =
      if (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω =
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermI : Integrable Term P)
    (hMI : Integrable M P) (hGI : Integrable G P) (hHI : Integrable H P)
    (hMzero : (∫ ω, M ω ∂P) = 0)
    (hGHnonpos : ∀ᵐ ω ∂P, G ω + H ω ≤ 0)
    (hIto : ∀ᵐ ω ∂P,
      Term ω + Cash ω = w x + M ω + G ω + H ω) :
    Integrable Cash P ∧
      (∫ ω, Term ω + Cash ω ∂P) ≤ w x ∧
      (∫ ω, Cash ω ∂P) ≤ w x ∧
      (∫⁻ ω, ∫⁻ s in
        paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω) ∂P) ≤
        ENNReal.ofReal (w x) := by sorry
