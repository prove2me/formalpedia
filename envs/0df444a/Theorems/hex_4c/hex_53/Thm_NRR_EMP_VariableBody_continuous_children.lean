-- Prove2me | Theorems.hex_4c.hex_53.Thm_NRR_EMP_VariableBody_continuous_children
-- name    : NRR.EMP.VariableBody.continuous_children
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:17.234328+00:00
-- url     : https://prove2.me/theorems/4c537c2f-179e-536a-9673-b245aeef0be3
-- title:
--   Variable Body: continuous children
-- statement:
--   **Continuity of the child family.** The whole finite family of canonical children depends
--   continuously on the parameter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L81-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L81-L84

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)

theorem NRR.EMP.VariableBody.continuous_children :
    Continuous fun z : BodySpace K A × X =>
      fun i => child sites hA hn z i := by sorry
