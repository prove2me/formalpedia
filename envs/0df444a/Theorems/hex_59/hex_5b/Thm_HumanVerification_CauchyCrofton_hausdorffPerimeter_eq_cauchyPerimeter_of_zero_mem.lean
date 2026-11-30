-- Prove2me | Theorems.hex_59.hex_5b.Thm_HumanVerification_CauchyCrofton_hausdorffPerimeter_eq_cauchyPerimeter_of_zero_mem
-- name    : HumanVerification.CauchyCrofton.hausdorffPerimeter_eq_cauchyPerimeter_of_zero_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:11:04.359839+00:00
-- url     : https://prove2.me/theorems/595ba108-fdc1-5950-95c0-3932f96b65c3
-- title:
--   Cauchy Crofton: hausdorff Perimeter eq cauchy Perimeter of zero mem
-- statement:
--   The bridge, for a body containing the origin in its interior.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Theorem.lean#L33-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Theorem.lean#L33-L69

import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Definitions.hex_4f.hex_03.Def_HumanVerification_CauchyCroftonStatement
import Definitions.hex_14.hex_29.Def_HumanVerification_CauchyCrofton_Theorem
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.hausdorffPerimeter_eq_cauchyPerimeter_of_zero_mem
    (K : Body) (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    hPerimeter K = cPerimeter K := by sorry
