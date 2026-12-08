-- Prove2me | Theorems.hex_a6.hex_b0.Thm_Noba2018_Periodic_lemma5_3
-- name    : Noba2018.Periodic.lemma5_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:45:35.590805+00:00
-- url     : https://prove2.me/theorems/a6b0d97e-9f50-559f-9a44-a15018442b1d
-- title:
--   Lemma 5.3: generator of the selected value
-- statement:
--   The candidate is q-harmonic up to a positive barrier and above it its generator equals minus the observation rate times the gain from paying down to the barrier.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Lemma 5.3, (5.10).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem lemma5_3 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    let b := candidate L q r W
    let f := profile L q r W V b
    ∀ x > 0, discountedGenerator L q f x =
      if x ≤ b then 0 else -r*(x-b+f b-f x) := by
  sorry

end Noba2018.Periodic
