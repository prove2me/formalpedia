-- Prove2me | Theorems.hex_84.hex_23.Thm_Noba2018_Periodic_classical_value
-- name    : Noba2018.Periodic.classical_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:43:26.460632+00:00
-- url     : https://prove2.me/theorems/8423f980-c86a-51f1-a51a-51a03b1c5364
-- title:
--   Remark 3.2(3): classical benchmark
-- statement:
--   The continuous-observation benchmark is the value of the classical barrier at the scale derivative minimum, with the boundary derivative convention inherited from Avram.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Remark 3.2(3), (3.17).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem classical_value {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    ∀ x ≥ 0, valueFunction L q x =
      ENNReal.ofReal (barrierValue W (classicalBarrier W) x) := by
  sorry

end Noba2018.Periodic
