-- Prove2me | Theorems.hex_74.hex_07.Thm_Kyprianou_Ch08_StageB_cappedExitPayoffLimitV1
-- name    : Kyprianou.Ch08.StageB.cappedExitPayoffLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:35:55.847859+00:00
-- url     : https://prove2.me/theorems/7407617b-7a62-5a98-9830-0dfc8392b86c
-- title:
--   Remove the deterministic cap from a positive-discount exit payoff
-- statement:
--   For upper-barrier contact and a bounded payoff before exit, capped discounts converge in expectation to the stopped discount.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Field

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.cappedExitPayoffLimitV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (H : ℝ → ℝ) (q a y : ℝ) (hq : 0 < q)
    (hH : ∀ z ≤ a, 0 ≤ H z ∧ H z ≤ H a)
    (hPath : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ w → Y t w ≤ a) ∧
      (∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → Y t w = a)) :
    let u := fun (n : ℕ) w => WithTop.recTopCoe (C := fun _ => ℝ≥0) n (fun t => min t n) (τ w)
    let F := fun (n : ℕ) w => Real.exp (-q * (u n w : ℝ)) * H (Y (u n w) w)
    (∀ n, Integrable (F n) P ∧ (∫ w, F n w ∂P) = H y) →
    H y = ∫ w, discountedAt q (τ w) * H a ∂P := by sorry
