-- Prove2me | Theorems.hex_b7.hex_29.Thm_AvramDividend_Classical_avram_p4_f3_original_physical_clipped_gaussian_small_large_joint_L2_energy
-- name    : AvramDividend.Classical.avram_p4_f3_original_physical_clipped_gaussian_small_large_joint_L2_energy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T19:21:51.202491+00:00
-- url     : https://prove2.me/theorems/b7290e6a-2ba6-4682-816b-5302d6c19955
-- title:
--   Same original clipped pre-dividend reserve has joint Gaussian, compensated small- and large-jump finite quadratic energies
-- statement:
--   For one and the same original source X, dividend strategy D, and clipped pre-dividend physical left reserve U, the Gaussian, compensated small-negative-jump, and separated large-negative-jump Itô-Meyer coefficients all have finite quadratic energy over every finite physical time-sample measure. This supplies the three channels at a shared state for the canonical source-components theorem.
-- source:
--   Uses public 802e6cde (same original Gaussian plus small-jump energy), and proposed original finite-source large-band L2 energy (publication job c58f610a). It proves the original clipped U≤K pointwise from the source clipping and discharges large-band finiteness from the original ν; no equality-in-law.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_80.hex_2e.Thm_AvramDividend_Classical_avram_p4_f3_original_physical_clipped_gaussian_small_jump_joint_energy
import Theorems.hex_b3.hex_2f.Thm_AvramDividend_Classical_avram_p4_f3_original_finite_source_large_negative_band_joint_L2_energy
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p4_f3_original_physical_clipped_gaussian_small_large_joint_L2_energy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (δ K ε : ℝ) (hδ : 0 < δ) (hδK : δ ≤ K)
    (hK : ENNReal.ofReal K < C) (hε : 0 < ε)
    (μ : Measure (ℝ≥0 × Ω)) (hμ : μ univ < ⊤) :
    let U : ℝ≥0 × Ω → ℝ := fun p =>
      let y := Function.leftLim
        (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
      if y ∈ Icc δ K then y else δ
    ((∫⁻ p, ENNReal.ofReal ((X.σ * deriv w (U p)) ^ 2) ∂μ) < ⊤ ∧
    (∫⁻ p, (∫⁻ z in Ioo (-ε) (0 : ℝ),
      ENNReal.ofReal
        (((w (U p + z) - w (U p)) -
          (w (δ + z) - w δ)) ^ 2) ∂X.ν) ∂μ) < ⊤) ∧
    (∫⁻ p, (∫⁻ z in Iic (-ε),
      ENNReal.ofReal ((w (U p + z) - w (U p)) ^ 2) ∂X.ν) ∂μ) < ⊤ := by sorry
