-- Prove2me | Theorems.hex_7e.hex_11.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_baseChainClosed
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.baseChainClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:56.654533+00:00
-- url     : https://prove2.me/theorems/7e11ade6-4912-5660-ad08-7ac689886086
-- title:
--   Relative Subdivision Cylinder Boundary: base Chain Closed
-- statement:
--   The triangulated boundary chain of the recursive cylinder is closed in every dimension.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L418-L459
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L418-L459

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.baseChainClosed
    (R : Type) [CommRing R] : ∀ d : Nat, BaseChainClosed R d := by sorry
