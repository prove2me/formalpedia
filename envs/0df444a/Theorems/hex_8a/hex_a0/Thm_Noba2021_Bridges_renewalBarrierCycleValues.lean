-- Prove2me | Theorems.hex_8a.hex_a0.Thm_Noba2021_Bridges_renewalBarrierCycleValues
-- name    : Noba2021.Bridges.renewalBarrierCycleValues
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:27:19.57571+00:00
-- url     : https://prove2.me/theorems/8aa0f26a-661d-58be-ae10-5197acf53b8c
-- title:
--   Exact geometric values for alternating barrier cycles
-- statement:
--   Solve the two renewal recurrences and sum the convergent geometric series.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.renewalBarrierCycleValues (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβ' : β < 1)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (L R : ℕ → ℝ)
    (hL0 : L 0 = α) (hR : ∀ n, R n = β*L n) (hL : ∀ n, L (n+1) = θ*R n) :
    Summable L ∧ Summable R ∧
    (∑' n, L n) = α/(1-β*θ) ∧ (∑' n, R n) = α*β/(1-β*θ) := by sorry
