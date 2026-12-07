-- Prove2me | Theorems.hex_ce.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_rational_left_seam_limit
-- name    : Kyprianou.Ch10.LampertiRepair.rational_left_seam_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:37:43.390387+00:00
-- url     : https://prove2.me/theorems/cedead1f-32ac-5d84-a5ce-af4ed577832c
-- title:
--   A right-continuous live path has a left limit when the rational seam test holds
-- statement:
--   Any violating real observation persists at a rational time to its right, before the seam.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.rational_left_seam_limit (f : ℝ≥0 → ℝ) (a : ℝ≥0) (v : ℝ)
    (hRight : ∀ t < a, ContinuousWithinAt f (Ici t) t) :
    (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
      (a : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
      Real.toNNReal (q : ℝ) < a →
      dist (f (Real.toNNReal (q : ℝ))) v ≤ 1 / ((n : ℝ)+1)) ↔
    Tendsto f (𝓝[<] a) (𝓝 v) := by sorry
