-- Prove2me | Theorems.hex_64.hex_31.Thm_HumanVerification_CauchyCrofton_inner_vtx_nrm_le
-- name    : HumanVerification.CauchyCrofton.inner_vtx_nrm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:44:12.065171+00:00
-- url     : https://prove2.me/theorems/6431f1be-64ee-5b60-bc05-66b5c6a4f66f
-- title:
--   Cauchy Crofton: inner vtx nrm le
-- statement:
--   **Supporting-line property.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L374-L377
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L374-L377

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.inner_vtx_nrm_le (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j k : ℤ) :
    (inner ℝ (vtx K A k) (nrm K A j) : ℝ) ≤ dd K A j := by sorry
