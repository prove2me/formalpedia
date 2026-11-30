-- Prove2me | Theorems.hex_a1.hex_2a.Thm_HumanVerification_CauchyCrofton_cross_smul_left
-- name    : HumanVerification.CauchyCrofton.cross_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:41:17.529622+00:00
-- url     : https://prove2.me/theorems/a12aac99-df88-42a8-81ac-400515b6071d
-- title:
--   Cauchy Crofton: cross smul left
-- statement:
--   The Cauchy Crofton construction uses the cross smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L38-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L38-L39

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.cross_smul_left (a : ℝ) (x y : Point2) : cross (a • x) y = a * cross x y := by sorry
