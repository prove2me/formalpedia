-- Prove2me | Theorems.hex_4e.hex_d0.Thm_AvramDividend_Classical_avram_p3_2_original_clipped_arbitrary_nonnegative_weights_positive_lintegral_zero
-- name    : AvramDividend.Classical.avram_p3_2_original_clipped_arbitrary_nonnegative_weights_positive_lintegral_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T17:39:06.161205+00:00
-- url     : https://prove2.me/theorems/4ed02621-cc37-4448-a0b2-76ca23baf974
-- title:
--   Original BV stopped nonlinear correction has zero positive outer integral under arbitrary nonnegative random cell weights
-- statement:
--   For original bounded-variation spectrally negative Levy X and true original dividend process D, clip each sample-dependent monotone physical grid at an arbitrary sample-dependent clock, allow random numbers of cells, and replace the exponential discount by completely arbitrary nonnegative sample- and cell-dependent real weights. The nonlinear non-increasing intrinsic residual then has zero positive outer integral with no integrability or predictability upgrade for the sampled weights.
-- source:
--   Uses original-X almost-sure monotone intrinsic residual 3c2f33da-f3ab-4a64-9515-4b9915de69b2 and Proved global monotonic cap-linear extension 5e9573dd-9dc4-423e-a46f-8048ae9f477d, cellwise negative increments times nonnegative weights, and zero positive outer integral.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_3c.hex_2f.Thm_AvramDividend_Classical_avram_p3_2_original_caplinear_intrinsic_uniform_stopping_grids
import Theorems.hex_5e.hex_95.Thm_AvramDividend_Classical_avram_chat07b_positive_cap_C1_extension_global_monotone_for_intrinsic_BV_residual
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_p3_2_original_clipped_arbitrary_nonnegative_weights_positive_lintegral_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {z : ℝ | 0 < z ∧ ENNReal.ofReal z < C})
    (hw_grad : ∀ z : ℝ, 0 < z →
      ENNReal.ofReal z < C → 1 ≤ deriv w z)
    (τ : Ω → ℝ≥0) (u : Ω → ℕ → ℝ≥0)
    (hu : ∀ ω, Monotone (u ω))
    (n : Ω → ℕ) (a : Ω → ℕ → ℝ)
    (ha : ∀ ω i, 0 ≤ a ω i) :
    let V : ℝ → ℝ := fun z =>
      if C = ⊤ then w z else if z ≤ C.toReal then w z
      else w C.toReal + (z - C.toReal)
    let G : Ω → ℝ := fun ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u ω i) (τ ω)
      let R : ℝ≥0 → ℝ := fun t =>
        ((t : ℝ) * X.drift - X.X t ω) -
          (∑' s : ℝ≥0, if 0 < s ∧ s ≤ t then
            ENNReal.ofReal
              (Function.leftLim (fun z : ℝ≥0 => X.X z ω) s - X.X s ω)
            else 0).toReal
      ∑ i : Fin (n ω),
        a ω i *
          (V (riskProcess X x D (v i) ω -
            (R (v (i + 1)) - R (v i))) -
           V (riskProcess X x D (v i) ω))
    (∫⁻ ω, ENNReal.ofReal (G ω) ∂P) = 0 := by sorry
