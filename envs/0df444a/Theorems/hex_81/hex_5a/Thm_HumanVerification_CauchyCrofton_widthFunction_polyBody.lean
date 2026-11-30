-- Prove2me | Theorems.hex_81.hex_5a.Thm_HumanVerification_CauchyCrofton_widthFunction_polyBody
-- name    : HumanVerification.CauchyCrofton.widthFunction_polyBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:42.962128+00:00
-- url     : https://prove2.me/theorems/815ac486-2449-5abb-a3f6-44bf86bd0039
-- title:
--   Cauchy Crofton: width Function poly Body
-- statement:
--   The width of the polygon is the range of the linear functional over its vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L170-L180
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L170-L180

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.widthFunction_polyBody (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {u : Point2} (hu : u ≠ 0) {M N : ℝ}
    (hMle : ∀ j : ℤ, (inner ℝ (vtx K A j) u : ℝ) ≤ M) (hMex : ∃ j : ℤ, (inner ℝ (vtx K A j) u : ℝ) = M)
    (hNle : ∀ j : ℤ, N ≤ (inner ℝ (vtx K A j) u : ℝ)) (hNex : ∃ j : ℤ, (inner ℝ (vtx K A j) u : ℝ) = N) :
    NRR.Geometry.ConvexBody.widthFunction (polyBody K A h0) u = M - N := by sorry
