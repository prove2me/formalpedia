-- Prove2me | Theorems.hex_bd.hex_93.Thm_AvramDividend_Classical_avram_locmoll_quadratic_laplace_difference
-- name    : AvramDividend.Classical.avram_locmoll_quadratic_laplace_difference
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:34:35.274881+00:00
-- url     : https://prove2.me/theorems/bd93db8d-7406-4c2e-bc66-6c39e0f26a12
-- title:
--   Second shifted Laplace difference equals Gaussian variance plus the weighted negative jump moment
-- statement:
--   Second shifted Laplace difference equals Gaussian variance plus the weighted negative jump moment
-- source:
--   Quadratic exponential compactification for stopped source mean identity 4df044e9-804c-40f7-b681-b6b53a9dcdeb

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_quadratic_laplace_difference
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ρ θ : ℝ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    X.ψ (ρ + 2*θ) - 2 * X.ψ (ρ+θ) + X.ψ ρ =
      X.σ^2 * θ^2 + ∫ y in Iio (0 : ℝ), Real.exp (ρ*y) * (Real.exp (θ*y)-1)^2 ∂X.ν := by sorry
