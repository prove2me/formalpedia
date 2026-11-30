-- Prove2me | Theorems.hex_89.hex_43.Thm_AvramDividend_Classical_avram_gbB53_original_finitecap_postpayment_gradient_grid_regular
-- name    : AvramDividend.Classical.avram_gbB53_original_finitecap_postpayment_gradient_grid_regular
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-11T12:42:24.888705+00:00
-- url     : https://prove2.me/theorems/8943dd46-4181-44bf-9a9f-902eb74b7630
-- title:
--   Original finite-cap postpayment gradient grid coefficients are measurable and uniformly bounded
-- statement:
--   For the original right-continuous filtration and admissible dividend strategy, the discounted postpayment reserve gradient clipped to a compact interior band and masked by a stopping time is strongly measurable at every deterministic grid point and uniformly bounded over all grids and indices.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology
noncomputable section

theorem AvramDividend.Classical.avram_gbB53_original_finitecap_postpayment_gradient_grid_regular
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
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m i,
      StronglyMeasurable (G m i) ∧ ∀ ω, |G m i ω| ≤ B := by sorry
