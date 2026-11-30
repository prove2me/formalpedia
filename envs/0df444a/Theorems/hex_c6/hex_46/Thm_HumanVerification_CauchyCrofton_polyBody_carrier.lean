-- Prove2me | Theorems.hex_c6.hex_46.Thm_HumanVerification_CauchyCrofton_polyBody_carrier
-- name    : HumanVerification.CauchyCrofton.polyBody_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:02.880119+00:00
-- url     : https://prove2.me/theorems/c6469f28-ba53-5dd7-84ae-4f452013517b
-- title:
--   Cauchy Crofton: poly Body carrier
-- statement:
--   The Cauchy Crofton construction uses the poly Body carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L577-L578
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L577-L578

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.polyBody_carrier (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    ((polyBody K A h0 : Body) : Set Point2) = polySet K A := by sorry

attribute [defeq] HumanVerification.CauchyCrofton.polyBody_carrier
