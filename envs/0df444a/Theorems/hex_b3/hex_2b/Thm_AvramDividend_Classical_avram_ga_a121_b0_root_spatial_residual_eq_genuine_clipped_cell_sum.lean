-- Prove2me | Theorems.hex_b3.hex_2b.Thm_AvramDividend_Classical_avram_ga_a121_b0_root_spatial_residual_eq_genuine_clipped_cell_sum
-- name    : AvramDividend.Classical.avram_ga_a121_b0_root_spatial_residual_eq_genuine_clipped_cell_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-13T10:03:43.6632+00:00
-- url     : https://prove2.me/theorems/b32ba1cb-e76c-42bd-b00d-eb2d7083d6c7
-- title:
--   Exact original b0 Gaussian triple spatial residual sum equals true clipped physical Gaussian cell generator residuals
-- statement:
--   For the original spectrally negative Lévy source X, original right-dividend D, stopped rho and physical uniform mesh, the three finite sums in the b0 positive interior root combine exactly into the single-cell compensated residual sum used by the certified physical full/cross/post partition and its one-sided positive inequality. The identity is pure source-faithful finite algebra, independent of a stopping-time approximation or Gaussian distribution substitution.
-- source:
--   Original b0d9951c spatial compensated triple sum, proven exact clipped physical source partition ga94, and the Proved one-sided full versus crossing bound ga107.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory AvramDividend.Classical
open scoped NNReal
noncomputable section

theorem AvramDividend.Classical.avram_ga_a121_b0_root_spatial_residual_eq_genuine_clipped_cell_sum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (w : ℝ → ℝ) (q : ℝ)
    (ω : Ω) (n m : ℕ) (ρ : ℝ≥0) :
    let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
    let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
    let v : ℕ → ℝ≥0 := fun i => min (s i) ρ
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
    let Y : ℝ≥0 → ℝ := fun t =>
      x + X.X t ω - rightLimit D t ω
    let R : ℕ → ℝ := fun i => X.X (s i + Δ) ω - X.X (s i) ω
    let Z : ℕ → ℝ := fun i => R i - (Δ : ℝ) * X.c
    let H : ℕ → ℝ := fun i =>
      E (s i) * (deriv w (Y (s i)) * Z i +
        (iteratedDeriv 2 w (Y (s i)) / 2) *
          (Z i^2 - (Δ : ℝ) * X.σ^2)) +
        (Δ : ℝ) * E (s i) * X.generator w (Y (s i))
    let U : ℕ → ℝ := fun i =>
      E (v (i + 1)) *
        (w (x + X.X (v (i + 1)) ω - rightLimit D (v i) ω) -
          w (Y (v i))) -
      (if s i < ρ then H i else 0)
    let A : ℕ → ℝ := fun i =>
      E (v (i + 1)) * (w (x + X.X (v (i + 1)) ω -
        rightLimit D (v i) ω) - w (Y (v i)))
    let B : ℕ → ℝ := fun i =>
      if s i < ρ then E (s i) * (deriv w (Y (s i)) * Z i +
        (iteratedDeriv 2 w (Y (s i)) / 2) *
          (Z i^2 - (Δ : ℝ) * X.σ^2)) else 0
    let G : ℕ → ℝ := fun i =>
      if s i < ρ then (Δ : ℝ) * E (s i) *
        X.generator w (Y (s i)) else 0
    (∑ i ∈ Finset.range m, A i) -
      (∑ i ∈ Finset.range m, B i) -
      (∑ i ∈ Finset.range m, G i) =
    ∑ i ∈ Finset.range m, U i := by sorry
