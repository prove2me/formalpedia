-- Prove2me | Theorems.hex_af.hex_61.Thm_NRR_EMP_VariableBody_isClosed_canonicalCellGraph
-- name    : NRR.EMP.VariableBody.isClosed_canonicalCellGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:46:45.421044+00:00
-- url     : https://prove2.me/theorems/af61519a-9f51-5504-95d5-68205285017c
-- title:
--   Variable Body: is Closed canonical Cell Graph
-- statement:
--   **Exact closedness of the canonical-cell graph.** The relation identifying a subbody with the
--   canonical power cell of its parameter is closed.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellContinuity.lean#L43-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellContinuity.lean#L43-L85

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

theorem NRR.EMP.VariableBody.isClosed_canonicalCellGraph
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    IsClosed (CanonicalCellGraph (K := K) sites hA hn i) := by sorry
