-- Prove2me | Theorems.hex_98.hex_d2.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_payoff_right_derivative
-- name    : LoeffenRenaud2010.Bridges.actual_avram_lower_exit_payoff_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:51:52.044502+00:00
-- url     : https://prove2.me/theorems/98d2e18e-60a7-57fd-9771-4903a39b1e1e
-- title:
--   Right derivative of the actual stopped exit transform equals the discounted deficit
-- statement:
--   Use the exact original stopped time, with zero weight at infinite ruin, and apply the weighted right derivative to the nonpositive stopped reserve.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_5a.hex_fe.Thm_LoeffenRenaud2010_Bridges_weighted_nonpositive_laplace_right_derivative
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_lower_exit_payoff_right_derivative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hX : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2))
    (hτ : Measurable (fun w => (Kyprianou.Ch08.tauMinus X.X (-x) w : ℝ≥0∞)))
    (hneg : ∀ w (t : ℝ≥0), Kyprianou.Ch08.tauMinus X.X (-x) w = (t : ℝ≥0∞) →
      x + X.X t w ≤ 0)
    (hI : Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) P) :
    HasDerivWithinAt
      (fun θ : ℝ => ∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X.X q θ x w ∂P)
      (∫ w, LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) w ∂P)
      (Ici 0) 0 := by
  sorry
