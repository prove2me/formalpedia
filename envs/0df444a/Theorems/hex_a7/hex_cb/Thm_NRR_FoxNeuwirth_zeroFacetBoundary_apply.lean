-- Prove2me | Theorems.hex_a7.hex_cb.Thm_NRR_FoxNeuwirth_zeroFacetBoundary_apply
-- name    : NRR.FoxNeuwirth.zeroFacetBoundary_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:41:34.944121+00:00
-- url     : https://prove2.me/theorems/a7cbe1d8-1ab7-5467-a79c-e7b6cf927eed
-- title:
--   Fox Neuwirth: zero Facet Boundary apply
-- statement:
--   The Fox Neuwirth construction uses the zero Facet Boundary apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopIncidenceComplex.lean#L54-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopIncidenceComplex.lean#L54-L57

import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p : Nat}
variable {R : Type*} [CommRing R]
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.zeroFacetBoundary_apply
    (chain : FacetChain p R) (u : PUnit) :
    zeroFacetBoundary chain u = 0 := by sorry

attribute [defeq] NRR.FoxNeuwirth.zeroFacetBoundary_apply
