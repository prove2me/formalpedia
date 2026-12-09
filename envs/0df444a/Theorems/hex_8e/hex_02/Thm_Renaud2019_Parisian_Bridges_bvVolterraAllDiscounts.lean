-- Prove2me | Theorems.hex_8e.hex_02.Thm_Renaud2019_Parisian_Bridges_bvVolterraAllDiscounts
-- name    : Renaud2019.Parisian.Bridges.bvVolterraAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:50:55.626158+00:00
-- url     : https://prove2.me/theorems/8e02eb3b-7461-5350-bce6-3980cb62613d
-- title:
--   General bounded-variation scale Volterra equation
-- statement:
--   The weighted jump-gap transform and the interval primitive transform determine the continuous scale by Laplace uniqueness; no absolute continuity of the Lévy measure is assumed.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_83.hex_04.Thm_Renaud2019_Parisian_Bridges_bvWeightedGap
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_da.hex_42.Thm_AvramDividend_Classical_scaleFunction_shiftedLaplace_integrable
import Theorems.hex_bd.hex_4a.Thm_AvramDividend_Classical_scaleFunction_shifted_laplace_transform
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic intervalIntegral
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

/-- The nonnegative-gap Volterra equation for general BV scales. The jump gap
is integrated as a nonnegative difference, so atoms and infinite activity
pose no change to the statement. -/

theorem Renaud2019.Parisian.Bridges.bvVolterraAllDiscounts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) (hBV : L.BoundedVariation) :
    let J (x : ℝ) := q*W x+(∫ y in Iio (0 : ℝ), W x-W (x+y) ∂L.ν)
    (∀ x > 0, IntervalIntegrable J volume 0 x) ∧
    ∀ x > 0, L.drift*W x = 1+∫ z in (0 : ℝ)..x, J z := by sorry
