-- Prove2me | Theorems.hex_88.hex_bb.Thm_AvramDividend_Classical_avram_p4_f5_original_stopped_liminf_localisation_certificate
-- name    : AvramDividend.Classical.avram_p4_f5_original_stopped_liminf_localisation_certificate
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T00:10:35.519295+00:00
-- url     : https://prove2.me/theorems/88bb79cb-7dd2-4dc8-a407-4bb82a890986
-- title:
--   Original compact stopped source rewards have uniform HJB mean budget and dominate the natural reward in liminf
-- statement:
--   At the exact original natural stopping time, construct actual compact stopped reward F_k from the source Lévy X, right dividend payments and Iic-Stieltjes Cash. Show the original stopped expected HJB inequality for each finite clock and that the exact natural reward lies almost surely below the ENNReal liminf of F_k. The lower-liminf formulation explicitly permits downward ruin overshoots where the local pre-jump terminal need not converge to the killed terminal.
-- source:
--   Original physical stopped Ito-Meyer finite-clock identity and mean upper bound, with a.e. lower-liminf dominance at ruin overshoots, creeping contact, cap and time/horizon atom. No UI or artificial process, source work still Open.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal

theorem AvramDividend.Classical.avram_p4_f5_original_stopped_liminf_localisation_certificate
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermMeas : AEStronglyMeasurable Term P)
    (hCashI : Integrable Cash P) :
    ∃ (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ),
      0 ≤ w x ∧
      (∀ k, IsStoppingTime 𝓕.rightCont
        (fun ω => (σ k ω : WithTop ℝ≥0))) ∧
      (∀ k ω, σ k ω ≤ τ ω) ∧
      (∀ k ω, F k ω =
        Real.exp (-(q * (σ k ω : ℝ))) *
          w (if σ k ω = 0 ∨
                (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
              x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
            else riskProcess X x D (σ k ω) ω) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s)))
          ∂(dividendMeasure D ω)).toReal) ∧
      (∀ k, Measurable (F k)) ∧
      (∀ k, Integrable (F k) P) ∧
      (∀ k, 0 ≤ᵐ[P] F k) ∧
      (∀ᵐ ω ∂P, ENNReal.ofReal (Term ω + Cash ω) ≤
        Filter.liminf (fun k => ENNReal.ofReal (F k ω)) atTop) ∧
      (∀ k, (∫ ω, F k ω ∂P) ≤ w x) := by sorry
