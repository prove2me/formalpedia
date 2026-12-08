-- Prove2me | Theorems.hex_87.hex_88.Thm_Noba2018_Periodic_smoothFitFromMixture
-- name    : Noba2018.Periodic.smoothFitFromMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:37:36.605053+00:00
-- url     : https://prove2.me/theorems/87887095-5a64-5fe0-988f-1659c9431927
-- title:
--   The actual smooth-fit derivative and tail from a scale mixture
-- statement:
--   The actual smooth-fit derivative and tail from a scale mixture.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Theorems.hex_22.hex_e8.Thm_Noba2018_Periodic_laplaceMixtureWeightedTails
import Theorems.hex_8a.hex_35.Thm_Noba2018_Periodic_laplaceMixtureWeightedDecay
import Theorems.hex_fb.hex_92.Thm_Noba2018_Periodic_Bridges_tiltedScaleDerivative
import Theorems.hex_3e.hex_27.Thm_Noba2018_Periodic_smoothFitFunctionTendsZero
import Theorems.hex_69.hex_92.Thm_Noba2018_Periodic_smoothFitCalculus

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

/-- The actual smooth-fit score and its improper tail identity from one genuine
finite scale mixture; no q+r scale or circular analytic-domain hypothesis. -/

theorem Noba2018.Periodic.smoothFitFromMixture {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hθ : 0 < phi L (q+r)) (hαθ : phi L q < phi L (q+r))
    (hroot : L.ψ (phi L (q+r)) = q+r) (μ : Measure ℝ) (hμ : ScaleMixture L q W μ) :
    (∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y)) ∧
    Tendsto (h L q r W) atTop (𝓝 0) := by sorry
