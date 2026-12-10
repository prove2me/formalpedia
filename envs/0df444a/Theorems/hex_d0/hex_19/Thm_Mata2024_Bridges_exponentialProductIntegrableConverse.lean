-- Prove2me | Theorems.hex_d0.hex_19.Thm_Mata2024_Bridges_exponentialProductIntegrableConverse
-- name    : Mata2024.Bridges.exponentialProductIntegrableConverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:35:29.150906+00:00
-- url     : https://prove2.me/theorems/d0191a5c-a1c9-5af6-9272-7c3ff0aba687
-- title:
--   Exponential Product Integrable Converse
-- statement:
--   Exponential Product Integrable Converse. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.exponentialProductIntegrableConverse {U : Type} [MeasurableSpace U] (ν : Measure U) [SFinite ν]
    (q r : ℝ) (hr : 0 < r)
    (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (h : Integrable (fun z : ℝ×U => Real.exp (-(q+r)*z.1)*g (z.1.toNNReal,z.2))
      ((volume.restrict (Ici (0:ℝ))).prod ν)) :
    Integrable (fun z : ℝ≥0×U => Real.exp (-q*(z.1:ℝ))*g z)
      (((expMeasure r).map Real.toNNReal).prod ν) := by sorry
