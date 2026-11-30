-- Prove2me | Theorems.hex_a5.hex_0e.Thm_NRR_FoxNeuwirth_card_shuffleIndex
-- name    : NRR.FoxNeuwirth.card_shuffleIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:15:30.835075+00:00
-- url     : https://prove2.me/theorems/a50eda60-1e45-5e53-a96f-6ccf627d58ce
-- title:
--   Fox Neuwirth: card shuffle Index
-- statement:
--   The Fox Neuwirth construction uses the card shuffle Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L47-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L47-L49

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
variable {p k : ℕ}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.card_shuffleIndex :
    Fintype.card (ShuffleIndex p k) = shuffleMultiplicity p k := by sorry
