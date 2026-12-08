-- Prove2me | Theorems.hex_d5.hex_b5.Thm_Noba2018_Periodic_slopeNonnegativeFromScaleMixture
-- name    : Noba2018.Periodic.slopeNonnegativeFromScaleMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:32:46.681836+00:00
-- url     : https://prove2.me/theorems/d5b553e8-49a8-5096-bb25-295423e33e0f
-- title:
--   slope Nonnegative From Scale Mixture
-- statement:
--   slope Nonnegative From Scale Mixture for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
import Theorems.hex_8f.hex_8e.Thm_Noba2018_Periodic_lowerSlopeFromMixture

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The nonnegative profile slope above the barrier uses only the signed
mixture's lower envelope, not the one-sign upper-cap or a clock on Ω. -/

theorem Noba2018.Periodic.slopeNonnegativeFromScaleMixture {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W V : ℝ → ℝ) (μ : Measure ℝ) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x) (hr : 0 < r)
    (hθ : 0 < phi L (q+r)) (hδ : 0 < deriv L.ψ (phi L (q+r)))
    (hC : 0 < phi L (q+r)*g L q r W b)
    (hw : 0 ≤ W 0) (hW : Monotone W)
    (hInv : IntegrableOn (fun t : ℝ => 1/t) (Ioi 0) μ)
    (hInt : IntegrableOn (fun t => Real.exp (-t*x)*mixtureG L q r W t b) (Ioi 0) μ)
    (hRep : deriv (profile L q r W V b) x = mixtureK L q r μ+
      r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*mixtureG L q r W t b ∂μ)/
        (phi L (q+r)*g L q r W b)) :
    0 ≤ deriv (profile L q r W V b) x := by sorry
