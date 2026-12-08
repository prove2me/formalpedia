-- Prove2me | Theorems.hex_c5.hex_4a.Thm_LoeffenRenaud2010_Bridges_expected_active_cell_budget
-- name    : LoeffenRenaud2010.Bridges.expected_active_cell_budget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:58:34.69512+00:00
-- url     : https://prove2.me/theorems/c54a49b6-3bd5-5199-89d7-83028156f11a
-- title:
--   Expected finite cash budget with any number of active cells
-- statement:
--   Uses each active-cell indicator, including paths stopped before the initial grid cell.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.expected_active_cell_budget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) (k : Ω → ℕ) (hk : ∀ w, k w ≤ N)
    (cash terminal : Ω → ℝ) (cell : ℕ → Ω → ℝ)
    (v : ℝ) (err : ℕ → ℝ)
    (hC : Integrable cash P) (hT : Integrable terminal P)
    (hI : ∀ i < N, Integrable (fun w => if i < k w then cell i w else 0) P)
    (hE : ∀ i < N, (∫ w, if i < k w then cell i w else 0 ∂P) ≤ err i)
    (hPath : ∀ᵐ w ∂P, cash w+terminal w ≤
      v+∑ i ∈ Finset.range (k w), cell i w) :
    (∫ w, cash w ∂P)+(∫ w, terminal w ∂P) ≤ v+∑ i ∈ Finset.range N, err i := by
  sorry
