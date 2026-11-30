-- Prove2me | Theorems.hex_9a.hex_50.Thm_AvramDividend_Classical_avram_bv_residual9_original_B_positivepart_integrable_zero
-- name    : AvramDividend.Classical.avram_bv_residual9_original_B_positivepart_integrable_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-07T11:08:16.274139+00:00
-- url     : https://prove2.me/theorems/9a50f7bf-f3dc-4a89-abd9-31e3741b8ef8
-- title:
--   Literal original stopped physical HJB and BV remainder B has zero integrable positive part
-- statement:
--   On the exact arbitrary stopped original physical grid, the literal original source B (generator sum plus raw BV jump residual) is almost surely nonpositive by a pre-existing Proved original-process theorem. Therefore max(B,0) is integrable with zero expectation, without assuming the potentially false signed L1 integrability of B. This one-sided statement can feed sound uniform-grid reductions.
-- source:
--   AVRAM BV-RESIDUAL9 round-three exact one-sided B bridge

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_81.hex_d7.Thm_AvramDividend_Classical_avram_p3_grid4_original_physical_B_full_pointwise_nonpositive_ae
import Theorems.hex_e8.hex_f0.Thm_AvramDividend_Classical_avram_bv_residual9_nonpositive_ae_positivepart_integrable_zero
open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_bv_residual9_original_B_positivepart_integrable_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (q : ℝ) (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (u : ℕ → ℕ → ℝ≥0)
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1)) :
    let B : ℕ → Ω → ℝ := fun n ω =>
      let Z : ℕ → ℝ := fun i => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
      (∑ i ∈ Finset.range (n + 1),
        if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
            0 < Z i ∧ ENNReal.ofReal (Z i) < C then
          Real.exp (-(q * (u n i : ℝ))) *
            (X.generator w (Z i) - q * w (Z i)) *
            ((u n (i + 1) : ℝ) - (u n i : ℝ))
        else 0) +
      (let J : ℝ≥0 → ℝ := fun t =>
          ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
            Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
          else 0
       let R : ℝ≥0 → ℝ := fun t =>
          ((t : ℝ) * X.drift - X.X t ω) - J t
       ∑ i ∈ Finset.range (n + 1),
         (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
             0 < Z i ∧ ENNReal.ofReal (Z i) < C then
           Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
          else 0) * (R (u n i) - R (u n (i + 1))))
    ∀ n, Integrable (fun ω => max (B n ω) 0) P ∧
      (∫ ω, max (B n ω) 0 ∂P) = 0 := by sorry
