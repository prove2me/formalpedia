-- Prove2me | Theorems.hex_78.hex_56.Thm_HumanVerification_CauchyCrofton_le_rad
-- name    : HumanVerification.CauchyCrofton.le_rad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:34:14.371529+00:00
-- url     : https://prove2.me/theorems/78562f93-81ec-5900-adc5-c7dfeaa19ca4
-- title:
--   Cauchy Crofton: le rad
-- statement:
--   Maximality of the radial function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L244-L245
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L244-L245

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.le_rad {t : ℝ} {θ : ℝ} (ht : 0 ≤ t) (htK : t • circleVec θ ∈ (K : Set Point2)) :
    t ≤ rad K θ := by sorry
