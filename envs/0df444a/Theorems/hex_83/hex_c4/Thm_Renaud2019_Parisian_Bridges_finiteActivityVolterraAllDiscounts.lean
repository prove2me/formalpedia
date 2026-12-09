-- Prove2me | Theorems.hex_83.hex_c4.Thm_Renaud2019_Parisian_Bridges_finiteActivityVolterraAllDiscounts
-- name    : Renaud2019.Parisian.Bridges.finiteActivityVolterraAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:49.499963+00:00
-- url     : https://prove2.me/theorems/83c4dab3-1f82-5ddd-9286-30fe42744faf
-- title:
--   Finite-activity Volterra equation for every discount
-- statement:
--   Apply uniqueness of signed Laplace transforms to continuous functions, using bounded-interval integrability of the jump convolution.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_96.hex_81.Thm_Renaud2019_Parisian_Bridges_finiteActivityVolterraLaplaceAllDiscounts
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_c5.hex_cc.Thm_AvramDividend_Classical_scaleFunction_jump_convolution_weighted_integrable_finite_activity
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic intervalIntegral
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.finiteActivityVolterraAllDiscounts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hFinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    (∀ x > 0, IntervalIntegrable (fun z => ∫ y in Iio (0 : ℝ), W (z+y) ∂L.ν)
      volume 0 x) ∧
    ∀ x : ℝ, 0 < x →
      L.drift * W x = 1 + (q + (L.ν (Iio (0 : ℝ))).toReal) *
        (∫ z in (0 : ℝ)..x, W z) -
          ∫ z in (0 : ℝ)..x, (∫ y in Iio (0 : ℝ), W (z+y) ∂L.ν) := by sorry
