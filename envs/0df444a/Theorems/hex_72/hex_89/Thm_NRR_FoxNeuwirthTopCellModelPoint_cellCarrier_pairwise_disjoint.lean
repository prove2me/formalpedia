-- Prove2me | Theorems.hex_72.hex_89.Thm_NRR_FoxNeuwirthTopCellModelPoint_cellCarrier_pairwise_disjoint
-- name    : NRR.FoxNeuwirthTopCellModelPoint.cellCarrier_pairwise_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:10.258969+00:00
-- url     : https://prove2.me/theorems/72893c12-4c3c-54a1-a80b-2af9fb86bc05
-- title:
--   Fox Neuwirth Top Cell Model Point: cell Carrier pairwise disjoint
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the cell Carrier pairwise disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L81-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L81-L88

import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_50.hex_6e.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellAtlas
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ}
open NRR.FoxNeuwirthTopCellModelPoint

theorem NRR.FoxNeuwirthTopCellModelPoint.cellCarrier_pairwise_disjoint
    {c d : FoxNeuwirthTopCell p} (hcd : c ≠ d) :
    Disjoint (cellCarrier c) (cellCarrier d) := by sorry
