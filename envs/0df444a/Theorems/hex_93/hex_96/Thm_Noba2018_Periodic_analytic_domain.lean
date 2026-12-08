-- Prove2me | Theorems.hex_93.hex_96.Thm_Noba2018_Periodic_analytic_domain
-- name    : Noba2018.Periodic.analytic_domain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:49:22.201764+00:00
-- url     : https://prove2.me/theorems/9396e8e7-a2f5-58e1-8d7b-1d140e9bea1c
-- title:
--   Support: positive roots, derivative integrability and candidate boundedness
-- statement:
--   The exponent tends to infinity and its derivative is strictly positive at both positive-discount roots. The bounded-variation drift is positive, the extended initial scale slope is nonnegative, the valuation denominator is strictly positive, the exponentially weighted second and third derivatives are integrable on every positive tail, and the candidate's defining set is bounded above.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; Remark 3.2, equations (3.11), (4.9)–(4.11) and Lemma 6.1.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem analytic_domain {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    Tendsto L.ψ atTop atTop ∧
    0 < deriv L.ψ (phi L q) ∧
    0 < deriv L.ψ (phi L (q+r)) ∧
    (L.BoundedVariation → 0 < L.drift) ∧
    0 ≤ derivZeroPlus W ∧
    (∀ b ≥ 0, 0 < phi L (q+r)*g L q r W b) ∧
    (∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b)) ∧
    (∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 3 W y) (Ioi b)) ∧
    BddAbove (insert 0 {b : ℝ | 0 < b ∧ 0 ≤ h L q r W b}) := by
  sorry

end Noba2018.Periodic
