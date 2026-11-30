-- Prove2me | Theorems.hex_4a.hex_3d.Thm_AvramDividend_Classical_avram_locmoll_quadratic_weighted_smalltime
-- name    : AvramDividend.Classical.avram_locmoll_quadratic_weighted_smalltime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:34:47.645589+00:00
-- url     : https://prove2.me/theorems/4a3dcc9a-1635-4667-8b79-78d38c4e51fb
-- title:
--   Normalised quadratic weighted exponential transition moments converge to the Lévy moment plus Gaussian atom
-- statement:
--   Normalised quadratic weighted exponential transition moments converge to the Lévy moment plus Gaussian atom
-- source:
--   Quadratic exponential compactification for stopped source mean identity 4df044e9-804c-40f7-b681-b6b53a9dcdeb

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_quadratic_weighted_smalltime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ρ θ : ℝ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    Tendsto (fun h : ℝ => (∫ ω, Real.exp (ρ * X.X h.toNNReal ω) *
      (Real.exp (θ * X.X h.toNNReal ω) - 1)^2 ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * θ^2 +
        ∫ y in Iio (0 : ℝ), Real.exp (ρ*y)*(Real.exp (θ*y)-1)^2 ∂X.ν)) := by sorry
