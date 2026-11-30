-- Prove2me | Theorems.hex_cf.hex_9c.Thm_AvramDividend_Classical_avram_a07_original_finitecap_frozen_discount_gap_L1
-- name    : AvramDividend.Classical.avram_a07_original_finitecap_frozen_discount_gap_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:53:16.357887+00:00
-- url     : https://prove2.me/theorems/cf9c8f3d-b5f3-5c66-bc83-12b6fbedf75e
-- title:
--   Finite-cap frozen versus paid discount discrepancy vanishes in expectation
-- statement:
--   The exact difference between the original source and discounted frozen-payoff increments is integrable and asymptotically has expected upper bound by every positive epsilon. This isolates the dividend-discount quadrature error from the stochastic generator.
-- source:
--   Avram–Palmowski–Pistorius verification: original physical stopped mesh, with exact source hypotheses.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section
open Filter

theorem AvramDividend.Classical.avram_a07_original_finitecap_frozen_discount_gap_L1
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
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    Integrable (Frozen m) P ∧ Integrable (Gap m) P ∧
    (∫ ω, Gap m ω ∂P) ≤ ε := by sorry
