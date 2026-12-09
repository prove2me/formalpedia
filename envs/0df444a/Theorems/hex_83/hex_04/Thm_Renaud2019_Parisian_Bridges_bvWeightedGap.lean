-- Prove2me | Theorems.hex_83.hex_04.Thm_Renaud2019_Parisian_Bridges_bvWeightedGap
-- name    : Renaud2019.Parisian.Bridges.bvWeightedGap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:33.52914+00:00
-- url     : https://prove2.me/theorems/830438e6-b728-53d2-9ec7-10bc66c9dbdf
-- title:
--   Weighted bounded-variation jump-gap transform
-- statement:
--   Take scale differences before integrating over the Lévy measure, then apply Fubini using the exact finite transform of each translated difference. This includes atomic and infinite-activity measures.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_da.hex_42.Thm_AvramDividend_Classical_scaleFunction_shiftedLaplace_integrable
import Theorems.hex_bd.hex_4a.Thm_AvramDividend_Classical_scaleFunction_shifted_laplace_transform
import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Laplace transform of the nonnegative jump gap in the bounded-variation
renewal equation. Cancellation is done per jump before integrating over the
possibly infinite Lévy measure. -/

theorem Renaud2019.Parisian.Bridges.bvWeightedGap {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (hBV : L.BoundedVariation)
    (θ : ℝ) (hθ : 1 ≤ θ) (hθq : q < L.ψ θ) :
    let J (x : ℝ) := ∫ y in Iio (0 : ℝ), W x-W (x+y) ∂L.ν
    IntegrableOn (fun x : ℝ => Real.exp (-(θ*x))*J x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*J x) =
      (L.drift*θ-L.ψ θ)*(L.ψ θ-q)⁻¹ := by sorry
