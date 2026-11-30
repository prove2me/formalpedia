-- Prove2me | Theorems.hex_da.hex_d4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_FiniteSimplexDoubleBoundary_swapDeletedVertexPair_involutive
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.swapDeletedVertexPair_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:53:39.184098+00:00
-- url     : https://prove2.me/theorems/dad4505c-1ea3-52cf-9425-62acbbb3e296
-- title:
--   Finite Simplex Double Boundary: swap Deleted Vertex Pair involutive
-- statement:
--   Swapping deleted vertices is an involution.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L100-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteSimplexDoubleBoundary.lean#L100-L104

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary.swapDeletedVertexPair_involutive (n : Nat) :
    Function.Involutive (swapDeletedVertexPair n) := by sorry
