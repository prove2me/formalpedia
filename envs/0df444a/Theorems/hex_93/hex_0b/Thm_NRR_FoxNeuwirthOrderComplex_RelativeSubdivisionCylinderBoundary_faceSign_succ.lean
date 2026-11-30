-- Prove2me | Theorems.hex_93.hex_0b.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_faceSign_succ
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.faceSign_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:54:17.826493+00:00
-- url     : https://prove2.me/theorems/930b6c57-a330-571d-b1c1-f6e1c1e14e77
-- title:
--   Relative Subdivision Cylinder Boundary: face Sign succ
-- statement:
--   Successor face signs differ from the corresponding base-boundary signs by a minus sign.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L111-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderBoundary.lean#L111-L115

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.faceSign_succ
    {R : Type} [CommRing R] {n : Nat} (j : Fin (n + 1)) :
    (SimplicialChain.faceSign j.succ : R) =
      -((-1 : R) ^ j.1) := by sorry
