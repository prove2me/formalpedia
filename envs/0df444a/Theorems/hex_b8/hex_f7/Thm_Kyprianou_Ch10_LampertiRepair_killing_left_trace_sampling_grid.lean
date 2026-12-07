-- Prove2me | Theorems.hex_b8.hex_f7.Thm_Kyprianou_Ch10_LampertiRepair_killing_left_trace_sampling_grid
-- name    : Kyprianou.Ch10.LampertiRepair.killing_left_trace_sampling_grid
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:28:13.714736+00:00
-- url     : https://prove2.me/theorems/b8f78783-d037-54de-aec5-b90ac870b740
-- title:
--   Measurable countable sampling grid approaching a killing seam from the left
-- statement:
--   Use a strictly lower floor-grid location and bound its distance to the seam by twice the mesh.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.killing_left_trace_sampling_grid :
    let k (n : ℕ) (s : ℝ≥0) : ℕ := ⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊ - 1
    let d (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((n : ℝ≥0) + 1)
    (∀ n, Measurable (k n)) ∧ ∀ s : ℝ≥0, 0 < s →
      (∀ n, d n (k n s) < s) ∧ Tendsto (fun n => d n (k n s)) atTop (𝓝[<] s) := by sorry
