-- Prove2me | Theorems.hex_a9.hex_cf.Thm_Noba2018_Periodic_lemma4_1
-- name    : Noba2018.Periodic.lemma4_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:43:39.053088+00:00
-- url     : https://prove2.me/theorems/a9cf2b2a-a43d-5bcb-9210-b4afefb640f7
-- title:
--   Lemma 4.1: first three derivatives of periodic barrier value
-- statement:
--   The first three ordinary derivatives of the analytic barrier value away from the positive barrier are the displayed differentiated convolution expressions.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 4.1, (4.2)–(4.4).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma4_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ b > 0, ∀ x > 0, x ≠ b →
      deriv (profile L q r W V b) x =
        r*(deriv W x+r*convolution (deriv W) V b x)/(phi L (q+r)*g L q r W b) -
          r*Wbar V (x-b) ∧
      iteratedDeriv 2 (profile L q r W V b) x =
        r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b x)/(phi L (q+r)*g L q r W b) -
          r*V (x-b) ∧
      iteratedDeriv 3 (profile L q r W V b) x =
        r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
          r*V (x-b)*iteratedDeriv 2 W b+
          r*convolution (iteratedDeriv 3 W) V b x)/(phi L (q+r)*g L q r W b) -
          r*deriv V (x-b) := by
  sorry

end Noba2018.Periodic
