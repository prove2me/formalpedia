-- Prove2me | Theorems.hex_80.hex_3d.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_stageCell_ext
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:39.546013+00:00
-- url     : https://prove2.me/theorems/803d01a2-f24a-566f-9acf-2e4bcb4c8e1e
-- title:
--   Maximal Flag Code: stage Cell ext
-- statement:
--   A stage cell is determined by its retained bars, block numbers, and final permutation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L412-L425
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L412-L425

import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.stageCell_ext
    {z w : Code p} {i j : Fin p}
    (hbars : retainedBars z i = retainedBars w j)
    (hblock : ∀ x, stageBlock z i x = stageBlock w j x)
    (htop : z.top = w.top) :
    stageCell z i = stageCell w j := by sorry
