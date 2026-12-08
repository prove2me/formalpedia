-- Prove2me | Theorems.hex_d7.hex_3a.Thm_LoeffenRenaud2010_Bridges_actual_infinite_mean_surviving_terminal_loss
-- name    : LoeffenRenaud2010.Bridges.actual_infinite_mean_surviving_terminal_loss
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:28:59.89971+00:00
-- url     : https://prove2.me/theorems/d73a3cde-ceb0-58b8-b2f2-0f6ca9027760
-- title:
--   Positive survival under infinite mean jump loss entails infinite discounted deficit
-- statement:
--   Combine predictable capped exposure with the original marked compensator and exact pathwise ruin-loss bound.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_infinite_mean_surviving_terminal_loss {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q S K : ℝ) (hq : 0 ≤ q) (hK : 0 < K)
    (hm : ¬ LoeffenRenaud2010.finiteMean X.ν) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D)
    (hSurv : 0 < P {w | 0 < ruinTime X x D w}) :
    (∫⁻ w, ENNReal.ofReal (-LoeffenRenaud2010.discountedTerminal X q x S K D w) ∂P)=⊤ := by
  sorry
