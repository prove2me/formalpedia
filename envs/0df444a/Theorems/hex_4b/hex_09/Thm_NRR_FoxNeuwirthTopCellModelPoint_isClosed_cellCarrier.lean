-- Prove2me | Theorems.hex_4b.hex_09.Thm_NRR_FoxNeuwirthTopCellModelPoint_isClosed_cellCarrier
-- name    : NRR.FoxNeuwirthTopCellModelPoint.isClosed_cellCarrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:12.323877+00:00
-- url     : https://prove2.me/theorems/4b09cd3d-d612-530d-bbc2-68d392eba492
-- title:
--   Fox Neuwirth Top Cell Model Point: is Closed cell Carrier
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the is Closed cell Carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L66-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L66-L68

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

theorem NRR.FoxNeuwirthTopCellModelPoint.isClosed_cellCarrier (c : FoxNeuwirthTopCell p) :
    IsClosed (cellCarrier c) := by sorry
