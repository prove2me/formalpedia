-- Prove2me | Theorems.hex_be.hex_89.Thm_HumanVerification_CauchyCrofton_eq_vtx_left_of_mem_edge
-- name    : HumanVerification.CauchyCrofton.eq_vtx_left_of_mem_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:34.17546+00:00
-- url     : https://prove2.me/theorems/be892c21-2887-5915-b47d-dfa023e95d69
-- title:
--   Cauchy Crofton: eq vtx left of mem edge
-- statement:
--   A point of the `j`-th edge whose angle is the left endpoint is the left vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L693-L707
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L693-L707

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.eq_vtx_left_of_mem_edge (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j : ℤ} {x : Point2} (hx : x ∈ edge K A j) (hxt : x = ‖x‖ • circleVec (A.θ j)) :
    x = vtx K A j := by sorry
