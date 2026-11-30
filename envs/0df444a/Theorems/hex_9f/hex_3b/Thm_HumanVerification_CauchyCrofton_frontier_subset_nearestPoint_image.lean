-- Prove2me | Theorems.hex_9f.hex_3b.Thm_HumanVerification_CauchyCrofton_frontier_subset_nearestPoint_image
-- name    : HumanVerification.CauchyCrofton.frontier_subset_nearestPoint_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:31.4997+00:00
-- url     : https://prove2.me/theorems/9f3bc105-f46c-5e84-a38c-d74f375e65a1
-- title:
--   Cauchy Crofton: frontier subset nearest Point image
-- statement:
--   Every boundary point of an inner convex body is the nearest-point image of a boundary point
--   of an outer convex body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L133-L165
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/HausdorffMonotonicity.lean#L133-L165

import Definitions.hex_e3.hex_e5.Def_HumanVerification_CauchyCrofton_NearestProjection
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.frontier_subset_nearestPoint_image
    {K L : Body} (hKL : (K : Set Point2) ⊆ (L : Set Point2)) :
    frontier (K : Set Point2) ⊆ nearestPoint K '' frontier (L : Set Point2) := by sorry
