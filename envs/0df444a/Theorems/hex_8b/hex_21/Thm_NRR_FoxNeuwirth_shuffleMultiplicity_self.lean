-- Prove2me | Theorems.hex_8b.hex_21.Thm_NRR_FoxNeuwirth_shuffleMultiplicity_self
-- name    : NRR.FoxNeuwirth.shuffleMultiplicity_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:15:27.736833+00:00
-- url     : https://prove2.me/theorems/8b219207-5732-56e9-b999-8deee20ae496
-- title:
--   Fox Neuwirth: shuffle Multiplicity self
-- statement:
--   The Fox Neuwirth construction uses the shuffle Multiplicity self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L55-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PrimeBoundary.lean#L55-L57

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

theorem NRR.FoxNeuwirth.shuffleMultiplicity_self (p : ℕ) :
    shuffleMultiplicity p p = 1 := by sorry
