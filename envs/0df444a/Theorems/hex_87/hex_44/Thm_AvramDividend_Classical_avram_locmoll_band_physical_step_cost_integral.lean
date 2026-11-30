-- Prove2me | Theorems.hex_87.hex_44.Thm_AvramDividend_Classical_avram_locmoll_band_physical_step_cost_integral
-- name    : AvramDividend.Classical.avram_locmoll_band_physical_step_cost_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:42:01.106405+00:00
-- url     : https://prove2.me/theorems/87444d1e-81a5-5d0c-ba0c-ec6600bdc876
-- title:
--   Integral of the physical discounted cell secant equals chronological corrected value cost
-- statement:
--   Integral of the physical discounted cell secant equals chronological corrected value cost
-- source:
--   Exact physical dividend grid ledger b1fb1ecb-b85a-5b16-a96e-a6d7836b45a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_physical_step_cost_integral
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
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
    let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    let Cost : ℕ → ℝ := fun n =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
      let B' : ℝ≥0 → ℝ := fun r =>
        if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
        then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
      (g x - g (x - rightLimit D 0 ω)) +
        ∑ i ∈ Finset.range (k n), if v i < v (i+1) then E (v (i+1) : ℝ) *
          (g (Z i) - g (B' (v (i+1)))) else 0
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = E (r : ℝ))) →
    ∀ n, (∫ t, c n t * Q (a n t) (b n t) ∂μ) = Cost n := by sorry
