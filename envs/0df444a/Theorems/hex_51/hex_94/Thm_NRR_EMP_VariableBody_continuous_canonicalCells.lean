-- Prove2me | Theorems.hex_51.hex_94.Thm_NRR_EMP_VariableBody_continuous_canonicalCells
-- name    : NRR.EMP.VariableBody.continuous_canonicalCells
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:46:47.378161+00:00
-- url     : https://prove2.me/theorems/519482a2-473b-5695-a959-28d56c6d4f5a
-- title:
--   Variable Body: continuous canonical Cells
-- statement:
--   **Continuity of the finite cell family.** The whole finite family of canonical power cells
--   depends continuously on the parameter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellContinuity.lean#L98-L102
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellContinuity.lean#L98-L102

import Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.continuous_canonicalCells
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n) :
    Continuous fun z : BodySpace K A × X =>
      fun i => canonicalCell sites hA hn z i := by sorry
