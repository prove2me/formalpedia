-- Prove2me | Theorems.hex_cd.hex_77.Thm_Mata2024_Bridges_exponentialProductSignedOccupation
-- name    : Mata2024.Bridges.exponentialProductSignedOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:32:23.115262+00:00
-- url     : https://prove2.me/theorems/cd7796ed-5df0-58c2-bfde-18becc1d5cb5
-- title:
--   Exponential Product Signed Occupation
-- statement:
--   Exponential Product Signed Occupation. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.exponentialProductSignedOccupation {U : Type} [MeasurableSpace U] (ν : Measure U) [SFinite ν]
    (q r : ℝ) (hr : 0 < r)
    (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (h : Integrable (fun z : ℝ≥0×U => Real.exp (-q*(z.1:ℝ))*g z)
      (((expMeasure r).map Real.toNNReal).prod ν)) :
    Integrable (fun z : ℝ×U => Real.exp (-(q+r)*z.1)*g (z.1.toNNReal,z.2))
      ((volume.restrict (Ici (0:ℝ))).prod ν) ∧
    (∫ z : ℝ≥0×U,Real.exp (-q*(z.1:ℝ))*g z ∂((expMeasure r).map Real.toNNReal).prod ν) =
      r*(∫ u, (∫ t in Ici (0:ℝ),Real.exp (-(q+r)*t)*g (t.toNNReal,u)) ∂ν) := by sorry
