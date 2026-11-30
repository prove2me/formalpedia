-- Prove2me | Theorems.hex_d1.hex_88.Thm_NRR_EMP_VariableBody_norm_mem_parent_le_parentRadius
-- name    : NRR.EMP.VariableBody.norm_mem_parent_le_parentRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:47:41.797198+00:00
-- url     : https://prove2.me/theorems/d1884f6a-944a-514d-ab75-7201dd496aea
-- title:
--   Variable Body: norm mem parent le parent Radius
-- statement:
--   The Variable Body construction uses the norm mem parent le parent Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L110-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L110-L113

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem NRR.EMP.VariableBody.norm_mem_parent_le_parentRadius
    (K : Geometry.ConvexBody Plane) {y : Plane} (hy : y ∈ (K : Set Plane)) :
    ‖y‖ ≤ parentRadius K := by sorry
