-- Prove2me | Theorems.hex_61.hex_6b.Thm_NRR_EMP_VariableBody_child_body
-- name    : NRR.EMP.VariableBody.child_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:10.982691+00:00
-- url     : https://prove2.me/theorems/616bc260-046c-5dd1-aa40-47d19b11d1b0
-- title:
--   Variable Body: child body
-- statement:
--   The Variable Body construction uses the child body property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L48-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L48-L51

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]

theorem NRR.EMP.VariableBody.child_body
    (z : BodySpace K A × X) (i : Fin n) :
    (child sites hA hn z i).body = canonicalCell sites hA hn z i := by sorry

attribute [defeq] NRR.EMP.VariableBody.child_body
