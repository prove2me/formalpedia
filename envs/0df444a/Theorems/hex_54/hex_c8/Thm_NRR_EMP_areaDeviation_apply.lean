-- Prove2me | Theorems.hex_54.hex_c8.Thm_NRR_EMP_areaDeviation_apply
-- name    : NRR.EMP.areaDeviation_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:06:22.028546+00:00
-- url     : https://prove2.me/theorems/54c8b026-960f-5532-a99d-f57da8c91325
-- title:
--   EMP: area Deviation apply
-- statement:
--   The EMP construction uses the area Deviation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L65-L67
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/AreaVectorTarget.lean#L65-L67

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.areaDeviation_apply
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaDeviation K s w i = EMP.areaVec K s w i - EMP.equalAreaTarget K n i := by sorry

attribute [defeq] NRR.EMP.areaDeviation_apply
