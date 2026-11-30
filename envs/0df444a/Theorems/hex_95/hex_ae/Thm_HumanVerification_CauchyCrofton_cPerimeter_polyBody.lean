-- Prove2me | Theorems.hex_95.hex_ae.Thm_HumanVerification_CauchyCrofton_cPerimeter_polyBody
-- name    : HumanVerification.CauchyCrofton.cPerimeter_polyBody
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:00:20.088701+00:00
-- url     : https://prove2.me/theorems/95ae9154-5add-58ec-890e-f74a8252461f
-- title:
--   Cauchy Crofton: c Perimeter poly Body
-- statement:
--   **Cauchy perimeter of the inscribed polygon.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L318-L344
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L318-L344

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.cPerimeter_polyBody (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    cPerimeter (polyBody K A h0) = ENNReal.ofReal (edgeLengthSum K A) := by sorry
