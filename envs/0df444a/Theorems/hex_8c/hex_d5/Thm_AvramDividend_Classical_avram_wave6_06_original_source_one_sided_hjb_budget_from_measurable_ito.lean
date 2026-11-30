-- Prove2me | Theorems.hex_8c.hex_d5.Thm_AvramDividend_Classical_avram_wave6_06_original_source_one_sided_hjb_budget_from_measurable_ito
-- name    : AvramDividend.Classical.avram_wave6_06_original_source_one_sided_hjb_budget_from_measurable_ito
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T22:17:00.603481+00:00
-- url     : https://prove2.me/theorems/8cd5e123-92e4-4c3f-be0b-068f1001d219
-- title:
--   Original ruin-stopped source HJB supersolution and one-sided Ito bound imply full discounted dividends under measurable localisation
-- statement:
--   For the actual original spectrally negative Levy path, admissible dividends, finite capped stopped clock and original ruin, positive discount and source HJB generator and derivative inequalities, and corrected boundary w(0)>=0, one-sided Ito-Meyer domination with a centred integrable martingale and nonpositive integrable drift implies the expected terminal-plus-complete-Stieltjes cash bound. Only a.e. strong measurability, not independent integrability, of the original terminal and cash observables is assumed; both integrabilities are proved from the one-sided budget via Proved 30b2e334, then Proved 06a07e43 delivers the exact real and ENNReal expected dividend bound. BV C1 and UBV C2 branches remain distinct. The one-sided Ito domination and source martingale/drift facts remain explicit open stochastic premises.
-- source:
--   Avram Prop 4(i) Eq (5.11)-(5.13); composition of two already Proved source-faithful conditional bridge theorems 30b2e334 and 06a07e43.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_06.hex_a0.Thm_AvramDividend_Classical_avram_wave6_06_original_one_sided_hjb_expected_budget
import Theorems.hex_30.hex_b2.Thm_AvramDividend_Classical_avram_wave6_06_original_one_sided_budget_integrability_from_measurability

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
noncomputable section

theorem AvramDividend.Classical.avram_wave6_06_original_source_one_sided_hjb_budget_from_measurable_ito
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hw_smooth : (¬ X.BoundedVariation → ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation → ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}))
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (hτBound : ∀ ω, τ ω ≤ T)
    (hτ : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (W Cash Term M G H : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermMeas : AEStronglyMeasurable Term P)
    (hCashMeas : AEStronglyMeasurable Cash P)
    (hMI : Integrable M P) (hGI : Integrable G P) (hHI : Integrable H P)
    (hMzero : (∫ ω, M ω ∂P) = 0)
    (hGHnonpos : ∀ᵐ ω ∂P, G ω + H ω ≤ 0)
    (hUpper : ∀ᵐ ω ∂P,
      Term ω + Cash ω ≤ w x + M ω + G ω + H ω) :
    Integrable Cash P ∧ (∫ ω, Term ω + Cash ω ∂P) ≤ w x ∧
    (∫ ω, Cash ω ∂P) ≤ w x ∧
    (∫⁻ ω, ∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω) ∂P) ≤ ENNReal.ofReal (w x) := by sorry
