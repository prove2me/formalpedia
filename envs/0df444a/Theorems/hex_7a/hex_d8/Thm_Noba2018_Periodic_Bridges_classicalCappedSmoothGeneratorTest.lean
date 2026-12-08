-- Prove2me | Theorems.hex_7a.hex_d8.Thm_Noba2018_Periodic_Bridges_classicalCappedSmoothGeneratorTest
-- name    : Noba2018.Periodic.Bridges.classicalCappedSmoothGeneratorTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:56:05.615406+00:00
-- url     : https://prove2.me/theorems/7ad8a2bf-7585-5890-8fe5-842e7b2801a7
-- title:
--   classicalCappedSmoothGeneratorTest
-- statement:
--   Pass the exact bounded classical estimate through the smooth right regularization and cofinal stopping limits, without first moments or a Standing hypothesis.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_e5.hex_87.Thm_Noba2018_Periodic_Bridges_classicalMonotoneSmoothUpperCap
import Theorems.hex_43.hex_19.Thm_Noba2018_Periodic_discounted_capped_transition_of_shift
import Theorems.hex_c3.hex_f9.Thm_Noba2018_Periodic_discounted_generator_continuous_on_smooth_local_band
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.Bridges
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Turn an unbounded smooth, nonnegative monotone test into a bounded
one without changing its local positive generator or unit gradient on the
chosen band. The smooth plateau identifies the actual transition with
the capped transition used by the available uniform expansion. -/

theorem Noba2018.Periodic.Bridges.classicalCappedSmoothGeneratorTest (X : SpectrallyNegativeLevy P 𝓕) (g : ℝ → ℝ)
    (q a δ R : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hg : ContDiff ℝ 2 g) (hgM : Monotone g) (hg0 : ∀ t, 0 ≤ g t)
    (hz : ∀ t ≤ -a, g t = 0)
    (hg' : ∀ t ≥ 0, 1 ≤ deriv g t)
    (hΓg : ∀ t ≥ 0, Noba2018.Periodic.discountedGenerator X q g t ≤ 0) :
    ∃ (w G : ℝ → ℝ) (M : ℝ),
      ContDiff ℝ 2 w ∧ Monotone w ∧ (∀ t, 0 ≤ w t) ∧ (∀ z, ‖w z‖ ≤ M) ∧
      (∀ t ≤ R+δ, w t = g t) ∧
      (∀ t ∈ Icc 0 (R+δ), 1 ≤ deriv w t) ∧
      ContinuousOn G (Icc 0 (R+δ)) ∧ Measurable G ∧
      (∀ t ∈ Icc δ (R+δ), G t ≤ 0) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc 0 (R+δ),
        |Real.exp (-q*h) * (∫ η, w (z+X.X h.toNNReal η) ∂P) - w z - h*G z| ≤ h*ε := by sorry
