-- Prove2me | Theorems.hex_69.hex_92.Thm_Noba2018_Periodic_smoothFitCalculus
-- name    : Noba2018.Periodic.smoothFitCalculus
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:03:19.527433+00:00
-- url     : https://prove2.me/theorems/6992cd14-fda2-55be-9723-76e16ebcdf77
-- title:
--   Derivative and tail representation of the smooth-fit function
-- statement:
--   Derivative and tail representation of the smooth-fit function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.smoothFitCalculus {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W : ℝ → ℝ)
    (hW : ∀ b > 0, HasDerivAt W (deriv W b) b)
    (hdW : ∀ b > 0, HasDerivAt (deriv W) (iteratedDeriv 2 W b) b)
    (hZ : ∀ b > 0, HasDerivAt (Ztilt L q r W) (g L q r W b) b)
    (hI : ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b))
    (hLim : Tendsto (h L q r W) atTop (𝓝 0)) :
    ∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) := by sorry
