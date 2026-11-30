-- Prove2me | Theorems.hex_cd.hex_6f.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_facetTuple_succ_eq_coneTuple
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.facetTuple_succ_eq_coneTuple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:32.830783+00:00
-- url     : https://prove2.me/theorems/cd6f1e80-430b-5b77-b9c4-f73759475eff
-- title:
--   Relative Subdivision Cylinder Boundary: facet Tuple succ eq cone Tuple
-- statement:
--   Every non-base facet is the cone over the corresponding facet of the base tuple.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L90-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L90-L101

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.facetTuple_succ_eq_coneTuple
    (d : Nat) (q : RelativeSubdivisionCylinderCombinatorics.Cell d) (j : Fin (d + 1)) :
    facetTuple d q j.succ =
      coneTuple (RelativeSubdivisionCylinderCombinatorics.apex d)
        (fun i : Fin d =>
          RelativeSubdivisionCylinderCombinatorics.Oriented.baseFacetVertex d q
            (j.succAbove i)) := by sorry
