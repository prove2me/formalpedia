-- Prove2me | Theorems.hex_62.hex_4f.Thm_HumanVerification_CauchyCrofton_polygon_hPerimeter_eq_cPerimeter
-- name    : HumanVerification.CauchyCrofton.polygon_hPerimeter_eq_cPerimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:01:30.883347+00:00
-- url     : https://prove2.me/theorems/624f9b14-4a16-5508-a4d0-321fb1d0a234
-- title:
--   Cauchy Crofton: polygon h Perimeter eq c Perimeter
-- statement:
--   **Cauchy–Crofton for the inscribed polygon.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L347-L349
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonCauchy.lean#L347-L349

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}

theorem HumanVerification.CauchyCrofton.polygon_hPerimeter_eq_cPerimeter (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    hPerimeter (polyBody K A h0) = cPerimeter (polyBody K A h0) := by sorry
