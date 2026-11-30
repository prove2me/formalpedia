-- Prove2me | Theorems.hex_a5.hex_1d.Thm_AvramDividend_Classical_avram_a07_finitecap_discount_gap_pathwise_upper
-- name    : AvramDividend.Classical.avram_a07_finitecap_discount_gap_pathwise_upper
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T08:26:47.267394+00:00
-- url     : https://prove2.me/theorems/a51dfbb5-6096-4f50-92f8-58d353ab29fe
-- title:
--   Finite-cap stopped frozen discount gap pathwise vanishing upper bound
-- statement:
--   For each positive tolerance there is a nonnegative deterministic slope bound such that the actual discount gap is bounded pathwise by that tolerance plus the mesh times cumulative dividends and the single possible zero crossing charge.
-- source:
--   A07 stopped grid discount gap estimate

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section
open Filter

theorem AvramDividend.Classical.avram_a07_finitecap_discount_gap_pathwise_upper
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (q : ℝ) (hq : 0 < q)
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
    (hFinite : C ≠ ⊤) :
  let V : ℝ → ℝ := fun z => if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let dPaid : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω then rightLimit D t ω else D t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω - dPaid t ω
  let Δ : ℕ → ℝ≥0 := fun m => (n : ℝ≥0) / ((m : ℝ≥0) + 1)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun m i ω => min ((i : ℝ≥0) * Δ m) (τ ω)
  let cell : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun s t ω =>
    (E t - E s) * V (Y t ω) +
      E s * (V (x + X.X t ω - dPaid s ω) - V (Y s ω))
  let Source : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    cell (g m i ω) (g m (i + 1) ω) ω
  let Frozen : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    (E (g m (i + 1) ω) * V (x + X.X (g m (i + 1) ω) ω -
      dPaid (g m i ω) ω) - E (g m i ω) * V (Y (g m i ω) ω))
  let Gap : ℕ → Ω → ℝ := fun m ω => Source m ω - Frozen m ω
  ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧ ∀ m ω,
    Gap m ω ≤ η + q * (Δ m : ℝ) * (L * rightLimit D (n : ℝ≥0) ω + w 0) := by sorry
