-- Prove2me | Theorems.hex_67.hex_da.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_single_apply_of_ne
-- name    : NRR.FoxNeuwirthOrderComplex.SimplicialChain.single_apply_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:31.502376+00:00
-- url     : https://prove2.me/theorems/67dacf8d-75b3-5e8c-b52b-02573be86703
-- title:
--   Simplicial Chain: single apply of ne
-- statement:
--   The Simplicial Chain construction uses the single apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L133-L136
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L133-L136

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

theorem NRR.FoxNeuwirthOrderComplex.SimplicialChain.single_apply_of_ne
    {s t : Simplex p d} (h : t ≠ s) :
    single (R := R) s t = 0 := by sorry
