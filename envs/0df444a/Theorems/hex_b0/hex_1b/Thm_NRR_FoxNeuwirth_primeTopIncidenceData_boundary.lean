-- Prove2me | Theorems.hex_b0.hex_1b.Thm_NRR_FoxNeuwirth_primeTopIncidenceData_boundary
-- name    : NRR.FoxNeuwirth.primeTopIncidenceData_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:41:35.07237+00:00
-- url     : https://prove2.me/theorems/b01bd961-55fc-5d46-ab1d-019e291bd171
-- title:
--   Fox Neuwirth: prime Top Incidence Data boundary
-- statement:
--   The Fox Neuwirth construction uses the prime Top Incidence Data boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopIncidenceComplex.lean#L104-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopIncidenceComplex.lean#L104-L107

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

theorem NRR.FoxNeuwirth.primeTopIncidenceData_boundary
    (hp : Nat.Prime p) :
    topIncidenceBoundary (primeTopIncidenceData hp).topChain = 0 := by sorry
