-- Prove2me | Theorems.hex_cb.hex_b9.Thm_Noba2018_Periodic_h_identity
-- name    : Noba2018.Periodic.h_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:44:25.230811+00:00
-- url     : https://prove2.me/theorems/cbb96b35-c424-5b0a-871c-8c36a664edc5
-- title:
--   Section 4.2: smooth-fit function and integral representation
-- statement:
--   The smooth-fit function has the derivative and exponentially weighted curvature representation from the paper, and tends to zero at infinity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Equations (4.8)–(4.11).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem h_identity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y)) ∧
    Tendsto (h L q r W) atTop (𝓝 0) := by
  sorry

end Noba2018.Periodic
