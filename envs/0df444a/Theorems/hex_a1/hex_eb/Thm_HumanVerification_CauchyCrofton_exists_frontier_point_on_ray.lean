-- Prove2me | Theorems.hex_a1.hex_eb.Thm_HumanVerification_CauchyCrofton_exists_frontier_point_on_ray
-- name    : HumanVerification.CauchyCrofton.exists_frontier_point_on_ray
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:31.676056+00:00
-- url     : https://prove2.me/theorems/a1eb5458-5ecf-5577-b3e2-31d83f47094f
-- title:
--   Cauchy Crofton: exists frontier point on ray
-- statement:
--   A ray from a point of a compact convex body leaves it through a boundary point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L82-L129
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L82-L129

import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.exists_frontier_point_on_ray
    (K : Body) {a v : Point2} (ha : a ∈ (K : Set Point2)) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ a + t • v ∈ frontier (K : Set Point2) ∧
      ∀ s : ℝ, 0 ≤ s → a + s • v ∈ (K : Set Point2) → s ≤ t := by sorry
