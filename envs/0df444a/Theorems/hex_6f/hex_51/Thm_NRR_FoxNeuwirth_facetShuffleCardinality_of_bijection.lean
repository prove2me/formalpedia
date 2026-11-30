-- Prove2me | Theorems.hex_6f.hex_51.Thm_NRR_FoxNeuwirth_facetShuffleCardinality_of_bijection
-- name    : NRR.FoxNeuwirth.facetShuffleCardinality_of_bijection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:36:04.28094+00:00
-- url     : https://prove2.me/theorems/6f5103df-d0e1-5099-afd6-5977ccf9c55a
-- title:
--   Fox Neuwirth: facet Shuffle Cardinality of bijection
-- statement:
--   The canonical shuffle bijection implies the required cardinality formula.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ActualCellularBoundary.lean#L260-L272
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ActualCellularBoundary.lean#L260-L272

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Definitions.hex_7a.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_ActualCellularBoundary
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
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.facetShuffleCardinality_of_bijection
    (hp : Nat.Prime p) (H : FacetShuffleBijection hp) :
    FacetShuffleCardinality hp := by sorry
