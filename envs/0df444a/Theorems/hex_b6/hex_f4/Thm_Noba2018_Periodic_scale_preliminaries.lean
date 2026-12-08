-- Prove2me | Theorems.hex_b6.hex_f4.Thm_Noba2018_Periodic_scale_preliminaries
-- name    : Noba2018.Periodic.scale_preliminaries
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:42:22.117269+00:00
-- url     : https://prove2.me/theorems/b6f42a99-60f4-5a6a-86a6-0dee291fd378
-- title:
--   Remark 3.1: scale-function origin and asymptotic behaviour
-- statement:
--   The positive Laplace roots are ordered. The scale value and extended right slope at zero have the bounded variation, Gaussian and jump-activity forms in the paper. The exponentially tilted scale increases to the reciprocal of the exponent derivative.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), Insurance: Mathematics and Economics 80, 29–44; arXiv:1708.01678, Remark 3.1, (3.9)–(3.11).

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem scale_preliminaries {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V) :
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = q} (phi L q) ∧
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = q+r} (phi L (q+r)) ∧
    0 < phi L q ∧ phi L q < phi L (q+r) ∧
    (L.BoundedVariation → W 0 = 1/L.drift) ∧
    (¬ L.BoundedVariation → W 0 = 0) ∧
    (0 < L.σ → rightSlopeZero W = ((2/L.σ^2 : ℝ) : EReal)) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) = ⊤ → rightSlopeZero W = ⊤) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) < ⊤ →
      rightSlopeZero W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal)) ∧
    MonotoneOn (fun x => Real.exp (-phi L q*x)*W x) (Ici 0) ∧
    Tendsto (fun x => Real.exp (-phi L q*x)*W x) atTop
      (𝓝 (1/deriv L.ψ (phi L q))) := by
  sorry

end Noba2018.Periodic
