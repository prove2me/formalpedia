-- Prove2me | Theorems.hex_92.hex_ca.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_eq_of_affineSubdivMap_eq_of_pos
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_eq_of_affineSubdivMap_eq_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:19:26.619079+00:00
-- url     : https://prove2.me/theorems/92cab504-18b3-4549-8898-0371b11af381
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter eq of affine Subdiv Map eq of pos
-- statement:
--   Equality of image points identifies every active barycentric-subdivision vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L304-L313
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L304-L313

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

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_eq_of_affineSubdivMap_eq_of_pos
    (n : Nat) (pi sigma : Equiv.Perm (Fin (n + 1)))
    (x y : Delta n)
    (hxy : affineSubdivMap n pi x = affineSubdivMap n sigma y)
    (r : Fin (n + 1)) (hr : 0 < x r) :
    prefixBarycenter n pi r = prefixBarycenter n sigma r := by sorry
