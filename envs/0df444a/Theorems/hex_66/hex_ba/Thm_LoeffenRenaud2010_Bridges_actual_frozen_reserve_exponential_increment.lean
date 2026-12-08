-- Prove2me | Theorems.hex_66.hex_ba.Thm_LoeffenRenaud2010_Bridges_actual_frozen_reserve_exponential_increment
-- name    : LoeffenRenaud2010.Bridges.actual_frozen_reserve_exponential_increment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:48:31.231992+00:00
-- url     : https://prove2.me/theorems/66bacc15-583a-5cf5-bfe8-3ebdd3c7ea6b
-- title:
--   The exact discounted exponential increment holds with dividends frozen and a past event
-- statement:
--   Use the conditional transform with the predictable pre-cell dividend multiplier and retain both signed terms.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal _root_.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_frozen_reserve_exponential_increment {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (s t : ℝ≥0) (hst : s ≤ t) (θ : ℝ) (hθ : 0 ≤ θ)
    (x q : ℝ) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) :
    let V := fun (r : ℝ≥0) w => Real.exp (-(q*(r:ℝ))) * Real.exp (θ*(x+X.X r w-rightLimit D s w))
    let i := fun w => if w ∈ A then V t w-V s w else 0
    let j := fun w => if w ∈ A then V s w *
      (Real.exp (((t - s : ℝ≥0) : ℝ)*(X.ψ θ-q))-1) else 0
    Integrable i P ∧ Integrable j P ∧ (∫ w, i w ∂P) = ∫ w, j w ∂P := by
  sorry
