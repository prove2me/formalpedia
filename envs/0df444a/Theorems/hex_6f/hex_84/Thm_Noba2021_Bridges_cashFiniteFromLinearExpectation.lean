-- Prove2me | Theorems.hex_6f.hex_84.Thm_Noba2021_Bridges_cashFiniteFromLinearExpectation
-- name    : Noba2021.Bridges.cashFiniteFromLinearExpectation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:15:36.197515+00:00
-- url     : https://prove2.me/theorems/6f844b13-3fa0-52a1-909b-b6aaac4b3e35
-- title:
--   Linear expected cumulative cash gives finite discounted value
-- statement:
--   The discounted unit cash envelope is summable when expected cumulative cash grows at most linearly.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_84.hex_fc.Thm_Noba2021_Bridges_cashCumulativeUnitBound
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cashFiniteFromLinearExpectation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q C : ℝ) (hq : 0 < q)
    (hB : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (A ((n:ℝ≥0)+1) ω) ∂P) ≤
      ENNReal.ofReal (C * ((n:ℝ) + 1))) :
    (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) < ⊤ := by sorry
