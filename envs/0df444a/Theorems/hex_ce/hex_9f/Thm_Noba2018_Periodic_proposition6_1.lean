-- Prove2me | Theorems.hex_ce.hex_9f.Thm_Noba2018_Periodic_proposition6_1
-- name    : Noba2018.Periodic.proposition6_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:47:26.972087+00:00
-- url     : https://prove2.me/theorems/ce9f622e-2686-5163-bee4-0b1acabca790
-- title:
--   Proposition 6.1: convergence to classical dividend value
-- statement:
--   For every nonnegative starting reserve the periodic optimal value converges pointwise to the classical barrier value as the observation intensity tends to infinity. The higher-discount scale family is required at every positive intensity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Proposition 6.1.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem proposition6_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)) :
    ∀ x ≥ 0, Tendsto
      (fun r => profile L q r W (V r) (candidate L q r W) x)
      atTop (𝓝 (barrierValue W (classicalBarrier W) x)) := by
  sorry

end Noba2018.Periodic
