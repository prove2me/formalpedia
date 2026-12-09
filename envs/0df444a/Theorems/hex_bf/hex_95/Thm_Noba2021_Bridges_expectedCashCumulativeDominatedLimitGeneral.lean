-- Prove2me | Theorems.hex_bf.hex_95.Thm_Noba2021_Bridges_expectedCashCumulativeDominatedLimitGeneral
-- name    : Noba2021.Bridges.expectedCashCumulativeDominatedLimitGeneral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:51:11.239409+00:00
-- url     : https://prove2.me/theorems/bf9555e2-fc5f-5235-9034-6f24de5f8faf
-- title:
--   Expected discounted cash converges under a separate dominating policy
-- statement:
--   Apply time dominated convergence on each path and then probability dominated convergence.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_12.hex_4d.Thm_Noba2021_Bridges_perpetualCashMeasurable
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_2c.hex_23.Thm_Noba2021_Bridges_cashCumulativeDominatedLimitGeneral
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.expectedCashCumulativeDominatedLimitGeneral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A D : ℝ≥0 → Ω → ℝ) (An : ℕ → ℝ≥0 → Ω → ℝ)
    (hDm : ∀ t, Measurable (D t)) (hM : ∀ n t, Measurable (An n t))
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hD : ∀ᵐ ω ∂P, Monotone (fun t => D t ω) ∧ 0 ≤ D 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => D s ω) (Ici t) t)
    (hAn : ∀ n, ∀ᵐ ω ∂P, Monotone (fun t => An n t ω) ∧ 0 ≤ An n 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => An n s ω) (Ici t) t)
    (hC : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => An n t ω) atTop (𝓝 (A t ω)) ∧ ∀ n, An n t ω ≤ D t ω)
    (q : ℝ) (hq : 0 < q)
    (hF : (∫⁻ ω, discountedIntegral q (fun t => D t ω) ∂P) < ⊤) :
    Tendsto (fun n => ∫⁻ ω, discountedIntegral q (fun t => An n t ω) ∂P) atTop
      (𝓝 (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P)) := by sorry
