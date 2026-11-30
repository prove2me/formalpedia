-- Prove2me | Theorems.hex_c0.hex_d1.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_sidePairing_tupleBoundaryWeight
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.sidePairing_tupleBoundaryWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:55.176159+00:00
-- url     : https://prove2.me/theorems/c0d1cd56-0658-58ba-85f9-0968c5baf560
-- title:
--   Relative Subdivision Cylinder Boundary: side Pairing tuple Boundary Weight
-- statement:
--   Taking the boundary of every recursive side cell gives the negative signed sum of the complete
--   lower-dimensional cylinder boundaries in the ambient spatial sides.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L364-L385
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L364-L385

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.sidePairing_tupleBoundaryWeight
    (R : Type) [CommRing R] (d : Nat)
    (W : (Fin (d + 1) → Delta (d + 1) × Set.Icc (0 : Real) 1) → R) :
    RelativeSubdivisionCylinderCombinatorics.Oriented.sidePairing R d
        (tupleBoundaryWeight (d + 1) W) =
      -(∑ k : Fin (d + 2), SimplicialChain.faceSign k *
        fullBoundaryPairing R d (fun v => W (sideTuple d k v))) := by sorry
