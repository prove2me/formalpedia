-- Prove2me | Theorems.hex_74.hex_ae.Thm_AvramDividend_Penalty2015_proposition5_5
-- name    : AvramDividend.Penalty2015.proposition5_5
-- status  : Open
-- author  : @WillR
-- created : 2026-12-01T19:11:20.239503+00:00
-- url     : https://prove2.me/theorems/74ae9c48-c2e4-51ff-a75e-3ebeacd6ad99
-- title:
--   Proposition 5.5 (Two-sided and reflected exit identities)
-- statement:
--   For a reserve strictly between two boundaries, the first identity allows a payoff on lower exit and a constant payment on upper exit. The second combines the lower-exit payoff of the process reflected at the upper boundary with a payment proportional to discounted regulator increments. The two expressions use ratios of scale functions and of their right derivatives respectively.
-- source:
--   Avram, Palmowski and Pistorius (2015), DOI 10.1214/14-AAP1038, Proposition 5.5.

import Definitions.hex_45.hex_9b.Def_AvramDividend_Penalty2015_GerberShiu

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology Interval

set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem proposition5_5 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (a : ℝ) (w : ℝ → ℝ) (hw : IsPayoff L.ν a w) :
    ∀ b δ β x : ℝ, a < x → x < b →
      let X := surplus L x
      let Tdown := entranceTime X (Iio a)
      let Tup := entranceTime X (Ioi b)
      let F := gerberFunction L q W (shiftPayoff a w)
      let D := upperRegulator X b
      let Y := fun t ω => X t ω - D t ω
      let τ := entranceTime Y (Iio a)
      let down := fun ω => if Tdown ω < Tup ω then discountedPayoff q X w Tdown ω else 0
      let up := fun ω => if Tup ω < Tdown ω then
        discountedPayoff q X (fun _ => 1) Tup ω else 0
      let reflected := discountedPayoff q Y w τ
      let dividends := stoppedRegulator q D τ
      Integrable down P ∧ Integrable up P ∧ Integrable reflected P ∧ Integrable dividends P ∧
      ((∫ ω, down ω ∂P) + δ * (∫ ω, up ω ∂P) =
        F (x - a) + W (x - a) * ((δ - F (b - a)) / W (b - a))) ∧
      ((∫ ω, reflected ω ∂P) + β * (∫ ω, dividends ω ∂P) =
        F (x - a) + W (x - a) *
          ((β - derivWithin F (Ici (b - a)) (b - a)) /
            derivWithin W (Ici (b - a)) (b - a))) := by
  sorry

end AvramDividend.Penalty2015
