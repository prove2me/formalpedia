-- Prove2me | Theorems.hex_b7.hex_e4.Thm_Noba2018_Periodic_Bridges_finiteActivityVolterraLaplaceNoStanding
-- name    : Noba2018.Periodic.Bridges.finiteActivityVolterraLaplaceNoStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:05:51.333531+00:00
-- url     : https://prove2.me/theorems/b7e4d3d2-216d-57b1-acfc-e26788c00291
-- title:
--   Laplace form of the finite-activity scale renewal relation
-- statement:
--   Take the Laplace transform of each term and substitute the finite-activity exponent without a finite-mean hypothesis.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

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

theorem Noba2018.Periodic.Bridges.finiteActivityVolterraLaplaceNoStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : RiskModel X)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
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
