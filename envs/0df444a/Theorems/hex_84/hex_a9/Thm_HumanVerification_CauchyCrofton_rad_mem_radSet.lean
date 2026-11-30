-- Prove2me | Theorems.hex_84.hex_a9.Thm_HumanVerification_CauchyCrofton_rad_mem_radSet
-- name    : HumanVerification.CauchyCrofton.rad_mem_radSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:44:30.144051+00:00
-- url     : https://prove2.me/theorems/84a98467-bf90-5819-86c4-3118445dc992
-- title:
--   Cauchy Crofton: rad mem rad Set
-- statement:
--   The Cauchy Crofton construction uses the rad mem rad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L233-L235
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean#L233-L235

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}

theorem HumanVerification.CauchyCrofton.rad_mem_radSet (h0 : (0 : Point2) ∈ (K : Set Point2)) (θ : ℝ) :
    rad K θ ∈ radSet K θ := by sorry
