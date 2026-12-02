-- Prove2me | Theorems.hex_90.hex_7d.Thm_AvramDividend_Penalty2015_proposition5_4
-- name    : AvramDividend.Penalty2015.proposition5_4
-- status  : Open
-- author  : @WillR
-- created : 2026-12-01T19:10:51.80483+00:00
-- url     : https://prove2.me/theorems/907d5f32-01fe-584f-a784-2f9ae0056534
-- title:
--   Proposition 5.4 (Unrestricted discounted ruin payoff)
-- statement:
--   For every initial reserve, the discounted ruin payoff is integrable. Its expectation is the canonical Gerber–Shiu transform minus the scale function times the coefficient in equation (5.9), which is determined by the boundary value, boundary derivative and Laplace transform of the jump-payoff term.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Proposition 5.4.

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem proposition5_4 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (w : ℝ → ℝ) (hw : IsPayoff L.ν 0 w) :
    ∀ x : ℝ,
      let payoff := discountedPayoff q (surplus L x) w (entranceTime (surplus L x) (Iio 0))
      Integrable payoff P ∧
        (∫ ω, payoff ω ∂P) = gerberFunction L q W w x - W x * gerberCoefficient L q w := by
  sorry

end AvramDividend.Penalty2015
