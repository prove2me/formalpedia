-- Prove2me | Theorems.hex_68.hex_90.Thm_P2M_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between__b30ee5e68a2c
-- name    : P2M_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between__b30ee5e68a2c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:40.010052+00:00
-- url     : https://prove2.me/theorems/6890d72d-1b56-566c-98ab-b5995133dfdd
-- title:
--   P2 M Human Verification Cauchy Crofton inner vtx gt of between  b30ee5e68a2c: P2 M Human Verification Cauchy Crofton inner vtx gt of between  b30ee5e68a2c
-- statement:
--   Variant of `inner_vtx_gt_of_between` with the strict bound on the left.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L290-L297
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L290-L297

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem P2M_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between__b30ee5e68a2c (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {n : Point2} {s : ℝ} (hs : 0 < s) {j i k : ℤ} (hji : j < i) (hik : i < k)
    (hspread : A.θ k - A.θ j ≤ Real.pi)
    (hj : s < (inner ℝ (vtx K A j) n : ℝ)) (hk : s ≤ (inner ℝ (vtx K A k) n : ℝ)) :
    s < (inner ℝ (vtx K A i) n : ℝ) := by sorry

alias «HumanVerification».«CauchyCrofton».«inner_vtx_gt_of_between'» := P2M_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between__b30ee5e68a2c
