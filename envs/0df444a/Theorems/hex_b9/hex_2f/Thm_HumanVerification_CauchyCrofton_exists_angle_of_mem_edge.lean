-- Prove2me | Theorems.hex_b9.hex_2f.Thm_HumanVerification_CauchyCrofton_exists_angle_of_mem_edge
-- name    : HumanVerification.CauchyCrofton.exists_angle_of_mem_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:23.199323+00:00
-- url     : https://prove2.me/theorems/b92f9167-e1ce-5ad2-a346-bef8c62e58a1
-- title:
--   Cauchy Crofton: exists angle of mem edge
-- statement:
--   Every point of the `j`-th edge has an angle in the `j`-th sector.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L672-L690
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L672-L690

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.exists_angle_of_mem_edge (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j : ℤ} {x : Point2} (hx : x ∈ edge K A j) :
    ∃ t, A.θ j ≤ t ∧ t ≤ A.θ (j + 1) ∧ x = ‖x‖ • circleVec t := by sorry
