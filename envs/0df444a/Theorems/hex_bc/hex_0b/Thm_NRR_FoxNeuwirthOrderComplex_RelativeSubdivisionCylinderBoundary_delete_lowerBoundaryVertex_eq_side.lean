-- Prove2me | Theorems.hex_bc.hex_0b.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_delete_lowerBoundaryVertex_eq_side
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.delete_lowerBoundaryVertex_eq_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:31.017573+00:00
-- url     : https://prove2.me/theorems/bc0b98d4-5825-5a3f-8b20-6a26f880758f
-- title:
--   Relative Subdivision Cylinder Boundary: delete lower Boundary Vertex eq side
-- statement:
--   A lower boundary face is the lower boundary tuple in the corresponding spatial side.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L243-L251
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L243-L251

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.delete_lowerBoundaryVertex_eq_side
    (d : Nat) (k : Fin (d + 2)) :
    deleteTuple (RelativeSubdivisionCylinderCombinatorics.lowerBoundaryVertex (d + 1)) k =
      sideTuple d k (RelativeSubdivisionCylinderCombinatorics.lowerBoundaryVertex d) := by sorry
