-- Prove2me | Theorems.hex_5b.hex_bb.Thm_NRR_FoxNeuwirthTopCellModelPoint_cellCarrier_cover
-- name    : NRR.FoxNeuwirthTopCellModelPoint.cellCarrier_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:25.27285+00:00
-- url     : https://prove2.me/theorems/5bbbd6a4-668a-5804-bfe1-4f73f4a54077
-- title:
--   Fox Neuwirth Top Cell Model Point: cell Carrier cover
-- statement:
--   The Fox Neuwirth Top Cell Model Point construction uses the cell Carrier cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L90-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellAtlas.lean#L90-L93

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

theorem NRR.FoxNeuwirthTopCellModelPoint.cellCarrier_cover :
    ⋃ c : FoxNeuwirthTopCell p, cellCarrier c = Set.univ := by sorry
