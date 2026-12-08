-- Prove2me | Theorems.hex_4c.hex_4b.Thm_Noba2018_Periodic_Bridges_sum_of_arrival_cash_recursion
-- name    : Noba2018.Periodic.Bridges.sum_of_arrival_cash_recursion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:17.351744+00:00
-- url     : https://prove2.me/theorems/4c4b1b60-d8e3-5067-b4fb-a35c5274f2ea
-- title:
--   Sum the finite-index arrival cash recurrence
-- statement:
--   Sum the finite-index arrival cash recurrence.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.sum_of_arrival_cash_recursion {S E : Type*} [MeasurableSpace E]
    (K : S → Measure E) (cash : E → ℝ≥0∞) (reset : E → S)
    (F : ℕ → S → ℝ≥0∞)
    (hF : ∀ n, Measurable (fun y => F n (reset y)))
    (h₀ : ∀ x, F 0 x = ∫⁻ y, cash y ∂K x)
    (hS : ∀ n x, F (n+1) x = ∫⁻ y, F n (reset y) ∂K x) :
    let v := fun n x => ∑ j ∈ Finset.range n, F j x
    (∀ x, v 0 x = 0) ∧
    (∀ n x, v (n+1) x = ∫⁻ y, cash y + v n (reset y) ∂K x) ∧
    (∀ x, (∑' j, F j x) = ⨆ n, v n x) := by sorry
