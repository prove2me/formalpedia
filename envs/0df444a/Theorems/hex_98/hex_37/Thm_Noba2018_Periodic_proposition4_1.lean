-- Prove2me | Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
-- name    : Noba2018.Periodic.proposition4_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:44:37.76738+00:00
-- url     : https://prove2.me/theorems/9837d4ba-ff8e-5fbd-b2a9-06e1661bbf21
-- title:
--   Proposition 4.1: existence and selection of the optimal candidate
-- statement:
--   If the initial smooth-fit function is positive there is a positive candidate below the classical barrier, satisfying the equation, with nonnegative smooth-fit function exactly up to that candidate. Otherwise the candidate is zero and the function is nonpositive everywhere positive.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Proposition 4.1, (4.12)–(4.13).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem proposition4_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    0 ≤ b ∧ b ≤ classicalBarrier W ∧
    (hPositiveAtZero L q r W →
      0 < b ∧ b < classicalBarrier W ∧ smoothFit L q r W b ∧
      ∀ y > 0, (0 ≤ h L q r W y ↔ y ≤ b)) ∧
    (¬ hPositiveAtZero L q r W →
      b = 0 ∧ ∀ y > 0, h L q r W y ≤ 0) := by
  sorry

end Noba2018.Periodic
