-- Prove2me | Theorems.hex_6a.hex_81.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_neg_weighted_sidePairing_eq_recursive_side_side
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.neg_weighted_sidePairing_eq_recursive_side_side
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:56.023866+00:00
-- url     : https://prove2.me/theorems/6a817088-2952-59af-9dc2-2641a91da5dc
-- title:
--   Relative Subdivision Cylinder Boundary: neg weighted side Pairing eq recursive side side
-- statement:
--   Expanding the remaining negative weighted recursive-side sum produces exactly the
--   codimension-two side-side sum.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L389-L415
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L389-L415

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.neg_weighted_sidePairing_eq_recursive_side_side
    (R : Type) [CommRing R] (n : Nat)
    (W : (Fin (n + 2) → Delta (n + 2) × Set.Icc (0 : Real) 1) → R) :
    -(∑ k : Fin (n + 3), SimplicialChain.faceSign k *
      RelativeSubdivisionCylinderCombinatorics.Oriented.sidePairing R n
        (fun v => W (sideTuple (n + 1) k v))) =
      ∑ k : Fin (n + 3), SimplicialChain.faceSign k *
        ∑ l : Fin (n + 2), SimplicialChain.faceSign l *
          ∑ q : RelativeSubdivisionCylinderCombinatorics.Cell n,
            RelativeSubdivisionCylinderCombinatorics.Oriented.coefficient R n q *
              W (fun i => RelativeSubdivisionCylinderCombinatorics.sidePoint (n + 1) k
                (RelativeSubdivisionCylinderCombinatorics.sidePoint n l
                  (RelativeSubdivisionCylinderCombinatorics.vertex n q i))) := by sorry
