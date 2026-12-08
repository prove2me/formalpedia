-- Prove2me | Theorems.hex_5f.hex_1c.Thm_Noba2018_Periodic_normalizedSmoothFitShape
-- name    : Noba2018.Periodic.normalizedSmoothFitShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:38:51.634403+00:00
-- url     : https://prove2.me/theorems/5f1c9350-d096-593e-b223-97bfeb174ae9
-- title:
--   normalized Smooth Fit Shape
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_86.hex_72.Thm_Noba2018_Periodic_normalizedLaplaceByParts
import Theorems.hex_5a.hex_41.Thm_Noba2018_Periodic_expWeightedTail

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.normalizedSmoothFitShape {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ)
    (hθ : 0 < phi L (q+r))
    (hD : ∀ y > 0, HasDerivAt (iteratedDeriv 2 W) (iteratedDeriv 3 W y) y)
    (h3 : ∀ y > 0, 0 < iteratedDeriv 3 W y)
    (h2 : ∀ y > classicalBarrier W, 0 < iteratedDeriv 2 W y)
    (hI2 : ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b))
    (hI3 : ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 3 W y) (Ioi b))
    (hh : ∀ b > 0,
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y))
    (b : ℝ) (hb : 0 < b) :
    (phi L (q+r)/r*Real.exp (phi L (q+r)*b))*h L q r W b =
      -(iteratedDeriv 2 W b + ∫ y in Ioi b,
        Real.exp (-phi L (q+r)*(y-b))*iteratedDeriv 3 W y) := by sorry
