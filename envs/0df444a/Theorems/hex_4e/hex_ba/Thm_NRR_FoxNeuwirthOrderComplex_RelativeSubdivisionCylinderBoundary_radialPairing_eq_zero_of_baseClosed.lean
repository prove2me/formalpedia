-- Prove2me | Theorems.hex_4e.hex_ba.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_radialPairing_eq_zero_of_baseClosed
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.radialPairing_eq_zero_of_baseClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:32.939744+00:00
-- url     : https://prove2.me/theorems/4eba38f1-1de6-50b4-8789-a374742bb241
-- title:
--   Relative Subdivision Cylinder Boundary: radial Pairing eq zero of base Closed
-- statement:
--   Closedness of the cone-base chain kills every radial cone facet.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L118-L169
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L118-L169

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.radialPairing_eq_zero_of_baseClosed
    (R : Type) [CommRing R] (d : Nat)
    (hclosed : BaseChainClosed R d)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) :
    (∑ q : RelativeSubdivisionCylinderCombinatorics.Cell d,
      RelativeSubdivisionCylinderCombinatorics.Oriented.coefficient R d q *
        ∑ j : Fin (d + 1),
          SimplicialChain.faceSign j.succ * W (facetTuple d q j.succ)) = 0 := by sorry
