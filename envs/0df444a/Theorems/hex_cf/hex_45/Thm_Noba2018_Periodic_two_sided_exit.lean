-- Prove2me | Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit
-- name    : Noba2018.Periodic.two_sided_exit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:41:57.379177+00:00
-- url     : https://prove2.me/theorems/cf45eaa3-482b-5f26-b9ef-523b4464bf51
-- title:
--   Section 3 (3.8): two-sided exit identities
-- statement:
--   The discounted upper-before-lower exit and lower-before-upper exit values are the scale ratio and the second-scale correction, respectively, for every start between the barriers.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Equation (3.8).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem two_sided_exit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V) :
    ∀ a > 0, ∀ x ∈ Icc (0 : ℝ) a,
      twoSidedExitExpectationCorrected L q a x = ENNReal.ofReal (W x/W a) ∧
      downExitValue L q a x = ENNReal.ofReal (Z q W x-Z q W a*W x/W a) := by
  sorry

end Noba2018.Periodic
