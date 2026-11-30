-- Prove2me | Theorems.hex_bb.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_coordinate_eq_sum_vertices
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_coordinate_eq_sum_vertices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:11.40778+00:00
-- url     : https://prove2.me/theorems/bb12ee65-cea1-5226-b5dc-7db59bd6b25b
-- title:
--   Affine Barycentric Subdivision: affine Comp Map coordinate eq sum vertices
-- statement:
--   Coordinatewise barycentric formula for an iterated affine chart.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L643-L668
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L643-L668

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_coordinate_eq_sum_vertices
    (n N : Nat)
    (rho : Fin N → Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (j : Fin (n + 1)) :
    affineCompMap n N rho x j =
      ∑ r : Fin (n + 1), x r *
        affineCompMap n N rho (stdSimplex.vertex (S := Real) r) j := by sorry
