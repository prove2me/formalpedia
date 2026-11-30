-- Prove2me | Theorems.hex_4a.hex_3f.Thm_NRR_EMP_VariableBody_parentRadius_nonneg
-- name    : NRR.EMP.VariableBody.parentRadius_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:47:49.48974+00:00
-- url     : https://prove2.me/theorems/4a3f1a4b-c619-5cf2-9d41-3f23c0af403f
-- title:
--   Variable Body: parent Radius nonneg
-- statement:
--   The Variable Body construction uses the parent Radius nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L107-L108
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L107-L108

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem NRR.EMP.VariableBody.parentRadius_nonneg (K : Geometry.ConvexBody Plane) : 0 ≤ parentRadius K := by sorry
