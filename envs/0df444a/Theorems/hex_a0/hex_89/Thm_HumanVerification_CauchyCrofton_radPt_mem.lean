-- Prove2me | Theorems.hex_a0.hex_89.Thm_HumanVerification_CauchyCrofton_radPt_mem
-- name    : HumanVerification.CauchyCrofton.radPt_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:33:15.688523+00:00
-- url     : https://prove2.me/theorems/a0893773-d8cd-582c-b8a7-033c3dccca54
-- title:
--   Cauchy Crofton: rad Pt mem
-- statement:
--   The Cauchy Crofton construction uses the rad Pt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L240-L241
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L240-L241

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.radPt_mem (h0 : (0 : Point2) ∈ (K : Set Point2)) (θ : ℝ) :
    radPt K θ ∈ (K : Set Point2) := by sorry
