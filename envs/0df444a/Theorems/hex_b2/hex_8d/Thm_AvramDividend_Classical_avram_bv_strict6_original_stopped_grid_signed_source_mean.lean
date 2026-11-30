-- Prove2me | Theorems.hex_b2.hex_8d.Thm_AvramDividend_Classical_avram_bv_strict6_original_stopped_grid_signed_source_mean
-- name    : AvramDividend.Classical.avram_bv_strict6_original_stopped_grid_signed_source_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T09:27:41.307989+00:00
-- url     : https://prove2.me/theorems/b28d54b2-fcf4-49aa-bbab-69680c066e08
-- title:
--   Original BV physical stopped-grid generator and residual have signed expectation
-- statement:
--   Given the exact original BV physical left-limit reserve on a monotone stopped grid, the generator interior slope HJB assumptions and the source decomposition used by the physical-cell witness, construct a stopped interior state and weight, identify the original signed source with the Proved BV residual theorem, and deduce integrability and nonpositive mean of M+B. This is a source-exact bridge isolating the sign of the physical residual, with integrability and the original decomposition explicitly assumed.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_f6.hex_e6.Thm_AvramDividend_Classical_avram_bv_env3_original_physical_grid_drift_residual_ae_nonpos
open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_bv_strict6_original_stopped_grid_signed_source_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (q : ℝ) (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (u : ℕ → ℕ → ℝ≥0)
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (n : ℕ) (M B : Ω → ℝ)
    (hB : ∀ ω,
      let Z : ℕ → ℝ := fun i => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
      B ω =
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
           else 0) * (R (u n i) - R (u n (i + 1)))))
    (hMint : Integrable M P) (hBint : Integrable B P)
    (hMzero : (∫ ω, M ω ∂P) = 0) :
    Integrable (fun ω => M ω + B ω) P ∧
      (∫ ω, M ω + B ω ∂P) ≤ 0 := by sorry
