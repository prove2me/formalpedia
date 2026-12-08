-- Prove2me | Theorems.hex_a6.hex_8a.Thm_Noba2018_Periodic_lemma3_1
-- name    : Noba2018.Periodic.lemma3_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:43:01.335781+00:00
-- url     : https://prove2.me/theorems/a68adbe9-7e07-5fc3-b609-8d9602feda9c
-- title:
--   Lemma 3.1: value of arbitrary periodic barrier
-- statement:
--   The actual discounted periodic-barrier dividends equal the scale-function expression, including the reduced formula below the barrier and the special formula at zero barrier.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 3.1, (3.15)–(3.16).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma3_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    ∀ b ≥ 0, ∀ x ≥ 0,
      actualBarrier L q x b T = ENNReal.ofReal (profile L q r W V b x) ∧
      0 ≤ profile L q r W V b x ∧
      (x ≤ b → profile L q r W V b x = r*W x/(phi L (q+r)*g L q r W b)) ∧
      (b = 0 → profile L q r W V b x =
        r*(V x-r*W 0*Wbar V x)/(phi L (q+r)*(phi L (q+r)-r*W 0)) -
          r*Wdouble V x) := by
  sorry

end Noba2018.Periodic
