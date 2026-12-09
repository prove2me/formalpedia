-- Prove2me | Theorems.hex_84.hex_00.Thm_Noba2021_Bridges_compactPathSupUnitBound
-- name    : Noba2021.Bridges.compactPathSupUnitBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:29:41.209208+00:00
-- url     : https://prove2.me/theorems/8400f979-c34c-5050-b0a6-f3d0c145292b
-- title:
--   Compact path supremum bounded by unit oscillations
-- statement:
--   Each value up to the finite horizon is bounded by the sum of maximal unit oscillations, including the final partial unit.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set
open scoped NNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.compactPathSupUnitBound (Y : ℝ≥0 → ℝ) (A : ℕ → ℝ) (h0 : Y 0 = 0)
    (hA : ∀ n : ℕ, ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t → t ≤ (n+1 : ℝ≥0) →
      |Y t - Y n| ≤ A n) (n : ℕ) (T : ℝ≥0) (hT : T ≤ (n+1 : ℝ≥0)) :
    BddAbove ((fun t => |Y t|) '' Icc 0 T) ∧
    0 ≤ LevyExtrema.SBA.runSup (fun t => |Y t|) T ∧
      LevyExtrema.SBA.runSup (fun t => |Y t|) T ≤ ∑ j ∈ Finset.range (n+1), A j := by sorry
