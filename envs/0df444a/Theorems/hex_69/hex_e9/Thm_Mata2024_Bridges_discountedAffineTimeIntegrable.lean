-- Prove2me | Theorems.hex_69.hex_e9.Thm_Mata2024_Bridges_discountedAffineTimeIntegrable
-- name    : Mata2024.Bridges.discountedAffineTimeIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:44.968459+00:00
-- url     : https://prove2.me/theorems/69e93279-4eb0-5d6f-a9ca-7ae1c13eef37
-- title:
--   Discounted Affine Time Integrable
-- statement:
--   Discounted Affine Time Integrable. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.discountedAffineTimeIntegrable (q : ℝ) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => Real.exp (-q*t)*(1+t)) (Ici 0) := by sorry
