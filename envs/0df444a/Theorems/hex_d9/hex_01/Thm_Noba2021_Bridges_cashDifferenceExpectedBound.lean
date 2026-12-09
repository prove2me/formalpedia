-- Prove2me | Theorems.hex_d9.hex_01.Thm_Noba2021_Bridges_cashDifferenceExpectedBound
-- name    : Noba2021.Bridges.cashDifferenceExpectedBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:41:42.77091+00:00
-- url     : https://prove2.me/theorems/d901348e-49df-55b4-8ddb-a5612f24dbc0
-- title:
--   Expected discounted cash difference bound
-- statement:
--   A common pathwise cash-difference bound remains valid under probability integration.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7d.hex_13.Thm_Noba2021_Bridges_cashDifferenceBound
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.cashDifferenceExpectedBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : ℝ≥0 → Ω → ℝ) (q e : ℝ) (hq : 0 ≤ q)
    (h : ∀ᵐ ω ∂P, Monotone (fun t => B t ω) ∧ 0 ≤ B 0 ω ∧
      (∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t) ∧
      Monotone (fun t => A t ω-B t ω) ∧ (∀ t, A t ω-B t ω ∈ Icc 0 e)) :
    let a := ∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P
    let b := ∫⁻ ω, discountedIntegral q (fun t => B t ω) ∂P
    b ≤ a ∧ a ≤ b + ENNReal.ofReal e := by sorry
