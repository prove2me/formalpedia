-- Prove2me | Theorems.hex_a0.hex_8c.Thm_AvramDividend_Classical_avram_bv_meas7_original_uniform_physical_grid_compensator_auto
-- name    : AvramDividend.Classical.avram_bv_meas7_original_uniform_physical_grid_compensator_auto
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T12:19:43.766954+00:00
-- url     : https://prove2.me/theorems/a08ce531-908d-46f5-ab11-8c204ce9d4ee
-- title:
--   Actual shrinking original physical grid has centred stopped-compensator source
-- statement:
--   For the genuine original spectrally negative bounded-variation Levy process X, its original admissible dividend strategy D, a positive horizon T, and every compact pre-reserve band index n, there exists a single strict-prefix physical grid u(n,i) starting at zero, ending exactly at T-T/(n+2), nondecreasing in every cell, with every step exactly T/(n+2). On this same u, the finite sum of original ruin-stopped compensated X.X negative-jump increments using the actual Levy measure X.nu is P-integrable and has mean exactly zero for every n. No independent integrability, predictability, equality-in-law or cash/value identity assumption is introduced.
-- source:
--   Combination of Proved/public c527d1bc exact original strict-prefix uniform physical geometry and Proved/public 8ee10b6c exact original compensated finite-grid L1 centring. This supplies the grid-and-M pair for the still-Open 2bc848f9 physical cell witness, without asserting its separate B, Err or cash inequality.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_c5.hex_27.Thm_AvramDividend_Classical_avram_p3_grid4_original_strict_prefix_uniform_physical_grid
import Theorems.hex_8e.hex_e1.Thm_AvramDividend_Classical_avram_bv_meas7_original_finite_physical_grid_increment_centered

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem AvramDividend.Classical.avram_bv_meas7_original_uniform_physical_grid_compensator_auto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (hq : 0 ≤ q)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 2)
    (hab : ∀ n, a n ≤ b n)
    (hBand : ∀ n, Icc (a n / 2) (b n) ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (T : ℝ) (hT : 0 < T) :
    ∃ u : ℕ → ℕ → ℝ≥0,
      (∀ n, u n 0 = 0) ∧
      (∀ n, ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2))) ∧
      (∀ n i, i < n + 1 → u n i ≤ u n (i + 1)) ∧
      (∀ n i, i < n + 1 →
        (u n (i + 1) : ℝ) - (u n i : ℝ) = T / ((n : ℝ) + 2)) ∧
      ∀ n : ℕ,
        let M : ℝ≥0 → Ω → ℝ := fun S ω =>
          let τ : Ω → ℝ≥0 := fun ω' =>
            (min (ruinTime X x D ω') (S : ℝ≥0∞)).toNNReal
          let E : Set (ℝ≥0 × Ω) := {p |
            (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧
            Function.leftLim
              (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc (a n) (b n)}
          let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
            if p.1 ∈ E ∧ p.2 < 0 then
              Real.exp (-(q * (p.1.1 : ℝ))) *
              (w (Function.leftLim
                (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1 + p.2) -
               w (Function.leftLim
                (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1))
            else 0
          let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
            if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
          let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω' =>
            ((Measure.count.restrict
              {u : ℝ≥0 | 0 < u ∧
                X.X u ω' - Function.leftLim (fun v : ℝ≥0 => X.X v ω') u ≠ 0}).map
              (fun u : ℝ≥0 => (u,
                X.X u ω' - Function.leftLim (fun v : ℝ≥0 => X.X v ω') u)))
          (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
          (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
            ∂(((volume : Measure ℝ).restrict (Icc 0 (S : ℝ))).map Real.toNNReal))
        Integrable (fun ω => Finset.sum (Finset.range (n + 1))
          (fun i => M (u n (i + 1)) ω - M (u n i) ω)) P ∧
        (∫ ω, (Finset.sum (Finset.range (n + 1))
          (fun i => M (u n (i + 1)) ω - M (u n i) ω)) ∂P) = 0 := by sorry
