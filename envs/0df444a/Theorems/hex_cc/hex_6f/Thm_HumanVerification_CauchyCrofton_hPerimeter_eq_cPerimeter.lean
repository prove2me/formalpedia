-- Prove2me | Theorems.hex_cc.hex_6f.Thm_HumanVerification_CauchyCrofton_hPerimeter_eq_cPerimeter
-- name    : HumanVerification.CauchyCrofton.hPerimeter_eq_cPerimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:02:31.432255+00:00
-- url     : https://prove2.me/theorems/cc6ff46b-456c-5d4c-b1ab-759e1f032c4d
-- title:
--   Cauchy Crofton: h Perimeter eq c Perimeter
-- statement:
--   **Cauchy–Crofton**, in terms of the two perimeter functionals.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Theorem.lean#L72-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Theorem.lean#L72-L84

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

theorem HumanVerification.CauchyCrofton.hPerimeter_eq_cPerimeter (K : Body) :
    hPerimeter K = cPerimeter K := by sorry
