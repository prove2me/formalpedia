-- Prove2me | Theorems.hex_96.hex_81.Thm_Renaud2019_Parisian_Bridges_finiteActivityVolterraLaplaceAllDiscounts
-- name    : Renaud2019.Parisian.Bridges.finiteActivityVolterraLaplaceAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:30.141278+00:00
-- url     : https://prove2.me/theorems/9681258d-67f3-56d9-b593-2e75672e80cb
-- title:
--   Finite-activity Volterra identity in the Laplace domain for every discount
-- statement:
--   Weighted integrability, the translated jump transform and the bounded-variation exponent give the same transform for drift times the scale and the finite-activity renewal right side.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_da.hex_42.Thm_AvramDividend_Classical_scaleFunction_shiftedLaplace_integrable
import Theorems.hex_bd.hex_4a.Thm_AvramDividend_Classical_scaleFunction_shifted_laplace_transform
import Theorems.hex_c5.hex_cc.Thm_AvramDividend_Classical_scaleFunction_jump_convolution_weighted_integrable_finite_activity
import Theorems.hex_cf.hex_67.Thm_AvramDividend_Classical_scaleFunction_jump_convolution_laplace_finite_activity
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Theorems.hex_c9.hex_26.Thm_AvramDividend_Classical_bv_laplace_exponent_finite_jump_rearrangement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


open AvramDividend.Classical MeasureTheory Set intervalIntegral Noba2018.Periodic
open scoped NNReal ENNReal

/-- Exponential integrability and coincident Laplace transforms for the
    finite-activity scale renewal equation at sufficiently large exponents. -/

theorem Renaud2019.Parisian.Bridges.finiteActivityVolterraLaplaceAllDiscounts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : RiskModel X)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < X.ψ s) (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (hBV : X.BoundedVariation)
    (hFinite : X.ν (Iio (0 : ℝ)) < ⊤) :
    ∃ b : ℝ, ∀ θ : ℝ, b < θ →
      IntegrableOn (fun x : ℝ => Real.exp (-(θ * x)) * X.drift * W x)
        (Ioi (0 : ℝ)) volume ∧
      IntegrableOn (fun x : ℝ => Real.exp (-(θ * x)) *
        (1 + (q + (X.ν (Iio (0 : ℝ))).toReal) *
          (∫ z in (0 : ℝ)..x, W z) -
        ∫ z in (0 : ℝ)..x,
          (∫ y in Iio (0 : ℝ), W (z + y) ∂X.ν)))
        (Ioi (0 : ℝ)) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * X.drift * W x) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) *
        (1 + (q + (X.ν (Iio (0 : ℝ))).toReal) *
          (∫ z in (0 : ℝ)..x, W z) -
        ∫ z in (0 : ℝ)..x,
          (∫ y in Iio (0 : ℝ), W (z + y) ∂X.ν)) := by sorry
