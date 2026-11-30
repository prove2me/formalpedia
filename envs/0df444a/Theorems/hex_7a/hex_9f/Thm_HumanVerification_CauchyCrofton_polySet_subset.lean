-- Prove2me | Theorems.hex_7a.hex_9f.Thm_HumanVerification_CauchyCrofton_polySet_subset
-- name    : HumanVerification.CauchyCrofton.polySet_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:38.342342+00:00
-- url     : https://prove2.me/theorems/7a9f5319-7507-5223-9d33-7b47aeb6ba76
-- title:
--   Cauchy Crofton: poly Set subset
-- statement:
--   The Cauchy Crofton construction uses the poly Set subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L204-L209
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicPolygon.lean#L204-L209

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}

theorem HumanVerification.CauchyCrofton.polySet_subset (h0 : (0 : Point2) ∈ (K : Set Point2)) :
    polySet K A ⊆ (K : Set Point2) := by sorry
