-- Prove2me | Theorems.hex_da.hex_9c.Thm_HumanVerification_CauchyCrofton_edge_subset_frontier
-- name    : HumanVerification.CauchyCrofton.edge_subset_frontier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:45:41.245059+00:00
-- url     : https://prove2.me/theorems/da9c5163-1633-587c-b737-f9acd836b0bc
-- title:
--   Cauchy Crofton: edge subset frontier
-- statement:
--   Every edge is contained in the boundary of the polygon.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L583-L608
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L583-L608

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.edge_subset_frontier (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j : ℤ) :
    edge K A j ⊆ frontier (polySet K A) := by sorry
