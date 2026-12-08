-- Prove2me | Theorems.hex_af.hex_a9.Thm_Noba2018_Periodic_optimality
-- name    : Noba2018.Periodic.optimality
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:46:48.323151+00:00
-- url     : https://prove2.me/theorems/afa90e1e-8920-5d09-a0a2-7311ca12fcef
-- title:
--   Section 5: global optimality of the periodic barrier
-- statement:
--   The actual periodic reflecting policy at the selected barrier attains the maximum discounted dividends over all admissible periodic policies, and its optimal value is the explicit scale expression.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Section 5, final paragraph.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem optimality {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    let b := candidate L q r W
    0 ≤ b ∧ ∀ x ≥ 0,
      IsPolicy L x T (barrierPayments L x b T) ∧
      actualBarrier L q x b T = optimalValue L q x T ∧
      optimalValue L q x T = ENNReal.ofReal (profile L q r W V b x) := by
  sorry

end Noba2018.Periodic
