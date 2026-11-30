-- Prove2me | Theorems.hex_75.hex_86.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RelativeSubdivisionOneStepBoundary_liftTuple_facetTuple
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.liftTuple_facetTuple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:34.640392+00:00
-- url     : https://prove2.me/theorems/7586b256-fcd7-5c73-b38f-ee128ce766ae
-- title:
--   Relative Subdivision One Step Boundary: lift Tuple facet Tuple
-- statement:
--   A local cylinder facet lifted through a refined top chart is exactly the corresponding global
--   facet occurrence signature.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L117-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionOneStepBoundary.lean#L117-L142

import Definitions.hex_f2.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundaryBase
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_c7.hex_ae.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionOneStepBoundary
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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open ExplicitAffineRelativeCollar
open EquivariantPrismVertexParameters
open RefinedAffineMap
open EquivariantPrismNonhorizontalCancellation
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RelativeSubdivisionOneStepBoundary.liftTuple_facetTuple
    (hp : Nat.Prime p) (N : Nat) (q : TopCell hp N)
    (r : RelativeSubdivisionCylinderCombinatorics.Cell
      (p - 1))
    (j : Fin (p + 1)) :
    liftTuple hp N q
        (RelativeSubdivisionCylinderBoundary.facetTuple
          (p - 1) r (fullFacetIndexEquiv hp j)) =
      (RelativeSubdivisionOneStepCells.cellSystem hp N).facetSignature ((q, r), j) := by sorry
