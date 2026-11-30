-- Prove2me | Theorems.hex_77.hex_c6.Thm_NRR_EMP_VariableBody_isClosed_canonicalCellLowerGraph
-- name    : NRR.EMP.VariableBody.isClosed_canonicalCellLowerGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:44:00.708815+00:00
-- url     : https://prove2.me/theorems/77c686bd-27c0-53fd-8db6-32f24ef388d6
-- title:
--   Variable Body: is Closed canonical Cell Lower Graph
-- statement:
--   The Variable Body construction uses the is Closed canonical Cell Lower Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellGraph.lean#L70-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CanonicalCellGraph.lean#L70-L106

import Definitions.hex_b9.hex_b9.Def_NRR_EMP_VariableBody_CanonicalCell
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Definitions.hex_b3.hex_89.Def_NRR_EMP_VariableBody_CanonicalCellGraph
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.isClosed_canonicalCellLowerGraph
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (i : Fin n) :
    IsClosed (CanonicalCellLowerGraph (K := K) sites hA hn i) := by sorry
