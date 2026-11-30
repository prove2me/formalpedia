-- Prove2me | Theorems.hex_b8.hex_bb.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_vertex_support_subset
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_vertex_support_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:12.381294+00:00
-- url     : https://prove2.me/theorems/b8bb71bb-0e7b-55f0-a375-7f673bb3352c
-- title:
--   Affine Barycentric Subdivision: affine Comp Map vertex support subset
-- statement:
--   The support of an active represented subdivision vertex is contained in the support of the
--   represented point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L672-L692
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L672-L692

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_vertex_support_subset
    (n N : Nat)
    (rho : Fin N → Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r j : Fin (n + 1))
    (hr : 0 < x r)
    (hj : 0 < affineCompMap n N rho
      (stdSimplex.vertex (S := Real) r) j) :
    0 < affineCompMap n N rho x j := by sorry
