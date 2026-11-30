-- Prove2me | Theorems.hex_b2.hex_cb.Thm_NRR_FoxNeuwirthTopCellModelPoint_range_cellParam
-- name    : NRR.FoxNeuwirthTopCellModelPoint.range_cellParam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:21.127897+00:00
-- url     : https://prove2.me/theorems/b2cb9d07-88a3-5701-b79a-bc6dc83c963b
-- title:
--   Fox Neuwirth Top Cell Model Point: range cell Param
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the range cell Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L54-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L54-L64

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

theorem NRR.FoxNeuwirthTopCellModelPoint.range_cellParam (c : FoxNeuwirthTopCell p) :
    Set.range (cellParam c) = cellCarrier c := by sorry
