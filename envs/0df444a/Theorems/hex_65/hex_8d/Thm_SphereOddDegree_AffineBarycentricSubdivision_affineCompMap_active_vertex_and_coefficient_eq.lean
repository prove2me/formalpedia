-- Prove2me | Theorems.hex_65.hex_8d.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_active_vertex_and_coefficient_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_active_vertex_and_coefficient_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:09.281454+00:00
-- url     : https://prove2.me/theorems/658d1dc6-d2e0-57a8-af87-b6892f1a3543
-- title:
--   Affine Barycentric Subdivision: affine Comp Map active vertex and coefficient eq
-- statement:
--   Carrier theorem for iterated barycentric subdivision of one standard simplex.
--
--   If two iterated top-simplex charts represent the same point, every active source coefficient is
--   identical and the corresponding represented subdivision vertex is the same geometric point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L527-L601
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L527-L601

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_active_vertex_and_coefficient_eq
    (n N : Nat)
    (rho sigma : Fin N → Equiv.Perm (Fin (n + 1)))
    (x y : Delta n)
    (hxy : affineCompMap n N rho x = affineCompMap n N sigma y)
    (r : Fin (n + 1)) (hr : 0 < x r) :
    affineCompMap n N rho (stdSimplex.vertex (S := Real) r) =
        affineCompMap n N sigma (stdSimplex.vertex (S := Real) r) ∧
      y r = x r := by sorry
