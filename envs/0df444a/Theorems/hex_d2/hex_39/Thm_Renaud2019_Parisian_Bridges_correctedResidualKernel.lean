-- Prove2me | Theorems.hex_d2.hex_39.Thm_Renaud2019_Parisian_Bridges_correctedResidualKernel
-- name    : Renaud2019.Parisian.Bridges.correctedResidualKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:31.023431+00:00
-- url     : https://prove2.me/theorems/d2392109-9fd0-51d6-b7a5-6ffd9a4e47bf
-- title:
--   Measurability and Tonelli fibre of the corrected jump residual
-- statement:
--   The nonnegative corrected jump residual has a measurable integrated kernel. On a band where a generator-domain cutoff agrees, fibre Bochner and nonnegative integrals agree through the ofReal map.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.correctedResidualKernel {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F w : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hR : ∀ u z, 0 ≤ F (u+z)-F u-deriv F u*z+z^2)
    (A : Set ℝ)
    (hI : ∀ u ∈ A, L.GeneratorIntegrable w u)
    (hw : ∀ u ∈ A, w u = F u)
    (hwd : ∀ u ∈ A, deriv w u = deriv F u)
    (hwz : ∀ u ∈ A, ∀ z ∈ Ioo (-1 : ℝ) 0, w (u+z) = F (u+z)) :
    let ν₀ := L.ν.restrict (Ioo (-1 : ℝ) 0)
    let J (u z : ℝ) := F (u+z)-F u-deriv F u*z+z^2
    let V (u : ℝ) := ∫ z, J u z ∂ν₀
    Measurable V ∧ (∀ u, 0 ≤ V u) ∧
    ∀ u ∈ A, Integrable (J u) ν₀ ∧ ENNReal.ofReal (V u) = ∫⁻ z, ENNReal.ofReal (J u z) ∂ν₀ := by sorry
