-- Prove2me | Theorems.hex_c7.hex_61.Thm_AvramDividend_Classical_avram_bridge20261122_original_stopped_ito_given_finite_sampled_driver_upcrossing_clocks
-- name    : AvramDividend.Classical.avram_bridge20261122_original_stopped_ito_given_finite_sampled_driver_upcrossing_clocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-22T22:26:26.699834+00:00
-- url     : https://prove2.me/theorems/c7612032-6301-40e1-932e-06148bdf5cdd
-- title:
--   Original physical stopped Ito residual conditional on genuine finite sampled driver upcrossing localisation
-- statement:
--   Original UBV stochastic stopped source and controlled ruin clip unchanged. Two proved finite-driver upcrossing results for the actual source X provide auxiliary localising-grid clock estimates. The Open child must still establish the connection with the controlled ruin clock and genuine physical stopped Ito residual.
-- source:
--   Connected Open original stopped source 750ad13b plus two remote-Proved finite sampled driver clock heads 1e643a54 and 4483dcae with eight dependent proofs.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem AvramDividend.Classical.avram_bridge20261122_original_stopped_ito_given_finite_sampled_driver_upcrossing_clocks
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
    (n : ℕ) (hn : 0 < n)
    (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (hDriverUpcrossing : (∀ (h : ℝ≥0) (a : ℝ) (n : ℕ) (ω : Ω),
(Nat.rec (motive := fun _ => Ω → WithTop ℝ≥0)
      (fun _ : Ω => (⊤ : WithTop ℝ≥0))
      (fun k σ ω =>
        min (if a < X.X ((k : ℝ≥0) * h) ω
          then (((k : ℝ≥0) * h) : WithTop ℝ≥0) else ⊤)
          (σ ω)) n) ω = ⊤ ↔
      ∀ k : ℕ, k < n → X.X ((k : ℝ≥0) * h) ω ≤ a) ∧
      (∀ (h : ℝ≥0) (a : ℝ) (n k : ℕ) (hk : k < n) (ω : Ω)
    (hhit : a < X.X ((k : ℝ≥0) * h) ω),
(Nat.rec (motive := fun _ => Ω → WithTop ℝ≥0)
      (fun _ : Ω => (⊤ : WithTop ℝ≥0))
      (fun j σ ω =>
        min (if a < X.X ((j : ℝ≥0) * h) ω
          then (((j : ℝ≥0) * h) : WithTop ℝ≥0) else ⊤)
          (σ ω)) n) ω ≤
      (((k : ℝ≥0) * h) : WithTop ℝ≥0))) :
    ∃ W Cash Term M G H : Ω → ℝ,
      (∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
        then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
        else riskProcess X x D (τ ω) ω) ∧
      (∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal) ∧
      (∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω)) ∧
      AEStronglyMeasurable Term P ∧
      Integrable M P ∧ Integrable G P ∧ Integrable H P ∧
      (∫ ω, M ω ∂P) = 0 ∧
      (∀ᵐ ω ∂P, G ω + H ω ≤ 0) ∧
      (∀ᵐ ω ∂P, Term ω + Cash ω ≤ w x + M ω + G ω + H ω) := by sorry
