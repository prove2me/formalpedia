-- Prove2me | Theorems.hex_6e.hex_ed.Thm_NRR_FoxNeuwirthOrderComplex_FoxNeuwirthChain_topChain_apply
-- name    : NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topChain_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:50.980201+00:00
-- url     : https://prove2.me/theorems/6eedd2b7-9993-502a-a0be-8647e8423666
-- title:
--   Fox Neuwirth Chain: top Chain apply
-- statement:
--   The Fox Neuwirth Chain construction uses the top Chain apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L235-L238
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L235-L238

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topChain_apply
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    topChain hp s = (affineBlockDeterminant hp s : ZMod p) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topChain_apply
