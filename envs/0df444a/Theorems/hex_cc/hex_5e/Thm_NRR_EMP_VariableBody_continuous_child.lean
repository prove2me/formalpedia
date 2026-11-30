-- Prove2me | Theorems.hex_cc.hex_5e.Thm_NRR_EMP_VariableBody_continuous_child
-- name    : NRR.EMP.VariableBody.continuous_child
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:47:10.765139+00:00
-- url     : https://prove2.me/theorems/cc5ec965-9ee8-55e4-b9fd-d3e54ed3a38a
-- title:
--   Variable Body: continuous child
-- statement:
--   **Continuity of the child.** Each canonical child depends continuously on the parameter, valued
--   in the compact Hausdorff hyperspace `BodySpace K (A / (n : ℝ))`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L74-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Children.lean#L74-L77

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)

theorem NRR.EMP.VariableBody.continuous_child (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      child sites hA hn z i := by sorry
