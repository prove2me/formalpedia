-- Prove2me | Theorems.hex_5e.hex_df.Thm_AvramDividend_Classical_avram_locmoll_band_masked_cell_bias_bound
-- name    : AvramDividend.Classical.avram_locmoll_band_masked_cell_bias_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:29.366887+00:00
-- url     : https://prove2.me/theorems/5edfd1d5-71d9-4937-a68d-dfb3a1c99599
-- title:
--   Uniform one-step expectation error on the compact reserve band bounds every masked cell
-- statement:
--   Uniform one-step expectation error on the compact reserve band bounds every masked cell
-- source:
--   Uniform small-time generator convergence and predictable masked bias 1eb9bc98-adbe-47be-abb8-d36439de3a51

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_masked_cell_bias_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω-rightLimit D t ω
    let A : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      E (u n (i+1))*f (x+X.X (u n (i+1)) ω-rightLimit D (u n i) ω) -
        E (u n i)*f (Y (u n i) ω) else 0
    let B : ℕ → ℕ → Ω → ℝ := fun n i ω => if u n i < θ ω then
      (T/((n : ℝ)+1))*E (u n i)*(X.generator g (Y (u n i) ω)-q*g (Y (u n i) ω))
      else 0
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ∈ Finset.range (n+1),
      |(∫ ω, A n i ω ∂P)-(∫ ω, B n i ω ∂P)| ≤ T/((n : ℝ)+1)*ε := by sorry
