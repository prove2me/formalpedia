-- Prove2me | Theorems.hex_5b.hex_d7.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_single_self
-- name    : NRR.FoxNeuwirthOrderComplex.SimplicialChain.single_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:30.05502+00:00
-- url     : https://prove2.me/theorems/5bd71b16-d8bd-58f8-9f4b-a9579c06059d
-- title:
--   Simplicial Chain: single self
-- statement:
--   The Simplicial Chain construction uses the single self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L129-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L129-L131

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
open NRR.FoxNeuwirthOrderComplex.SimplicialChain
noncomputable section
variable {R : Type*} [CommRing R]

theorem NRR.FoxNeuwirthOrderComplex.SimplicialChain.single_self (s : Simplex p d) :
    single (R := R) s s = 1 := by sorry
