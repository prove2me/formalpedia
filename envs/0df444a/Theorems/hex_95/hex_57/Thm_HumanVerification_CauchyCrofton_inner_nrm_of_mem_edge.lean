-- Prove2me | Theorems.hex_95.hex_57.Thm_HumanVerification_CauchyCrofton_inner_nrm_of_mem_edge
-- name    : HumanVerification.CauchyCrofton.inner_nrm_of_mem_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:29:01.701451+00:00
-- url     : https://prove2.me/theorems/95574981-cc63-5234-a18d-dada4236a0a4
-- title:
--   Cauchy Crofton: inner nrm of mem edge
-- statement:
--   Points of the `j`-th edge lie on the edge line.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L261-L265
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L261-L265

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.inner_nrm_of_mem_edge {j : ℤ} {x : Point2} (hx : x ∈ edge K A j) :
    (inner ℝ x (nrm K A j) : ℝ) = dd K A j := by sorry
