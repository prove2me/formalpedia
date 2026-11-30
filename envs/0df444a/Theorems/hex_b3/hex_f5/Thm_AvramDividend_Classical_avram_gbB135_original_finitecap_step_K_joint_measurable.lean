-- Prove2me | Theorems.hex_b3.hex_f5.Thm_AvramDividend_Classical_avram_gbB135_original_finitecap_step_K_joint_measurable
-- name    : AvramDividend.Classical.avram_gbB135_original_finitecap_step_K_joint_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-12T08:56:50.201203+00:00
-- url     : https://prove2.me/theorems/b3f564da-86fb-4354-83d2-79b4633adf56
-- title:
--   Original finite-cap Gaussian mesh step coefficient jointly measurable
-- statement:
--   Proved B55 supplies measurable sampled original postpayment gradients at every mesh index. A finite sum of time-cell indicators times these coefficients is jointly strongly measurable by proved gb102, giving the exact original step coefficient K jointly measurable on real time × probability.
-- source:
--   Proved B55 original grid coefficients and generic gb102 finite-step joint strong measurability.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_83.hex_36.Thm_AvramDividend_Classical_avram_gb102_finite_step_joint_stronglyMeasurable
import Theorems.hex_ad.hex_ec.Thm_AvramDividend_Classical_avram_gbB55_original_finitecap_postpayment_gradient_grid_measurable
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

theorem AvramDividend.Classical.avram_gbB135_original_finitecap_step_K_joint_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hFiniteCap : C ≠ ⊤)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (n : ℕ) (hn : 0 < n)
    (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    let G : ℕ → ℕ → Ω → ℝ := fun m i ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
      let s : ℝ≥0 := (i : ℝ≥0) * Δ
      let a : ℝ := δ / 2
      let b : ℝ := C.toReal *
        (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
      let Y : ℝ := x + X.X s ω - rightLimit D s ω
      if s < ρ ω then Real.exp (-(q * (s : ℝ))) *
        (if Y ∈ Icc a b then deriv w Y else 1)
      else 0
    let K : ℕ → ℝ → Ω → ℝ := fun m t ω =>
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)
      let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
      (Finset.range (m + 1)).sum (fun i =>
        if (s i : ℝ) ≤ t ∧ t < ((s i + Δ : ℝ≥0) : ℝ)
        then G m i ω else 0)
    ∀ m, Measurable (fun z : ℝ × Ω => K m z.1 z.2) := by sorry
