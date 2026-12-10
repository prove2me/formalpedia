-- Prove2me | Theorems.hex_68.hex_34.Thm_Mata2024_Bridges_equalMeshApproximatesNegative
-- name    : Mata2024.Bridges.equalMeshApproximatesNegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:22:37.179014+00:00
-- url     : https://prove2.me/theorems/683406dd-3d65-54db-9f5c-48a384f8395a
-- title:
--   Equal Mesh Approximates Negative
-- statement:
--   Equal Mesh Approximates Negative. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.equalMeshApproximatesNegative (X : ℝ≥0→ℝ) (hX : ∀ t, ContinuousWithinAt X (Ici t) t)
    (T : ℝ≥0) (hT : 0 < T) (s : ℝ≥0) (hs : s < T) (hNeg : X s < 0) :
    ∃ m : ℕ, ∃ k : Fin (2^m+1),
      X ((k.val:ℝ≥0)*(T/(2:ℝ≥0)^m)) < 0 := by sorry
