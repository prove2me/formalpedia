-- Prove2me | Theorems.hex_4b.hex_a5.Thm_NRR_FoxNeuwirth_topIncidenceBoundary_orientedTopChain_apply
-- name    : NRR.FoxNeuwirth.topIncidenceBoundary_orientedTopChain_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:41:37.928746+00:00
-- url     : https://prove2.me/theorems/4ba59286-c05e-5baa-9e43-d687b31a38e6
-- title:
--   Fox Neuwirth: top Incidence Boundary oriented Top Chain apply
-- statement:
--   Applying the top incidence map to the oriented top chain is exactly the previously defined
--   actual boundary coefficient.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopIncidenceComplex.lean#L74-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopIncidenceComplex.lean#L74-L78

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

theorem NRR.FoxNeuwirth.topIncidenceBoundary_orientedTopChain_apply
    (hp : Nat.Prime p) (a : BarredPermutation p) :
    topIncidenceBoundary (orientedTopChain hp) a =
      actualTopBoundaryCoefficient a := by sorry

attribute [defeq] NRR.FoxNeuwirth.topIncidenceBoundary_orientedTopChain_apply
