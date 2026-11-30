-- Prove2me | Theorems.hex_b2.hex_df.Thm_HumanVerification_CauchyCrofton_supportFunction_polyBody
-- name    : HumanVerification.CauchyCrofton.supportFunction_polyBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:56:42.415494+00:00
-- url     : https://prove2.me/theorems/b2dfd49f-e315-5702-9bf4-3f921a8f507b
-- title:
--   Cauchy Crofton: support Function poly Body
-- statement:
--   The support function of the polygon is the maximum of the vertex values.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L123-L167
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L123-L167

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.supportFunction_polyBody (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {w : Point2} (hw : w ≠ 0) {C : ℝ}
    (hle : ∀ j : ℤ, (inner ℝ (vtx K A j) w : ℝ) ≤ C)
    (hex : ∃ j : ℤ, (inner ℝ (vtx K A j) w : ℝ) = C) :
    NRR.Geometry.ConvexBody.supportFunction (polyBody K A h0) w = C := by sorry
