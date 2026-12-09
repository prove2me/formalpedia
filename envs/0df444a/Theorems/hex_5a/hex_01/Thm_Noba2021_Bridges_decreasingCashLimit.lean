-- Prove2me | Theorems.hex_5a.hex_01.Thm_Noba2021_Bridges_decreasingCashLimit
-- name    : Noba2021.Bridges.decreasingCashLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:36:55.954884+00:00
-- url     : https://prove2.me/theorems/5a01ccfc-6bb7-597e-b094-ef4a568f63de
-- title:
--   Decreasing cumulative cash has a right-continuous limit
-- statement:
--   Monotonicity and right continuity pass to an infimum and retain the cumulative difference order.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.decreasingCashLimit (A : ℕ → ℝ≥0 → ℝ)
    (hn : ∀ n t, 0 ≤ A n t)
    (hm : ∀ n, Monotone (A n))
    (hr : ∀ n t, ContinuousWithinAt (A n) (Ici t) t)
    (ha : ∀ t, Antitone (fun n => A n t))
    (hg : ∀ n m, n ≤ m → Monotone (fun t => A n t-A m t)) :
    let B (t : ℝ≥0) := ⨅ n, A n t
    (∀ t, 0 ≤ B t) ∧ Monotone B ∧
      (∀ t, ContinuousWithinAt B (Ici t) t) ∧
      (∀ t, Tendsto (fun n => A n t) atTop (𝓝 (B t))) ∧
      (∀ n, Monotone (fun t => A n t-B t) ∧ 0 ≤ A n 0-B 0 ∧
        ∀ t, ContinuousWithinAt (fun u => A n u-B u) (Ici t) t) := by sorry
