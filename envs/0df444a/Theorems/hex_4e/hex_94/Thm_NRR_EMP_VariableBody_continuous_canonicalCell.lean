-- Prove2me | Theorems.hex_4e.hex_94.Thm_NRR_EMP_VariableBody_continuous_canonicalCell
-- name    : NRR.EMP.VariableBody.continuous_canonicalCell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:46:45.279987+00:00
-- url     : https://prove2.me/theorems/4e946313-3cfe-514e-8808-8ee5f8b13e70
-- title:
--   Variable Body: continuous canonical Cell
-- statement:
--   **Continuity of the canonical cell.** Each canonical power cell depends continuously on the
--   parameter, valued in the compact Hausdorff hyperspace `ConvexSubbody K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellContinuity.lean#L89-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellContinuity.lean#L89-L94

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

theorem NRR.EMP.VariableBody.continuous_canonicalCell
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      canonicalCell sites hA hn z i := by sorry
