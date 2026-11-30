-- Prove2me | Theorems.hex_6a.hex_89.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_FiniteSimplexDoubleBoundary_swapDeletedVertexPair_ne
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.swapDeletedVertexPair_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:01.767826+00:00
-- url     : https://prove2.me/theorems/6a899190-9f6d-5886-99d9-f6fdfd7c5306
-- title:
--   Finite Simplex Double Boundary: swap Deleted Vertex Pair ne
-- statement:
--   No ordered pair of distinct vertices is fixed by swapping.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L107-L111
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L107-L111

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.swapDeletedVertexPair_ne (n : Nat) (z : DeletedVertexPair n) :
    swapDeletedVertexPair n z ≠ z := by sorry
