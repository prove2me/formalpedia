-- Prove2me | Theorems.hex_97.hex_58.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixSet_eq_of_affineSubdivMap_eq_of_pos
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixSet_eq_of_affineSubdivMap_eq_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:04.86513+00:00
-- url     : https://prove2.me/theorems/9758f4a2-529f-5e82-b067-8d7e6626893d
-- title:
--   Affine Barycentric Subdivision: prefix Set eq of affine Subdiv Map eq of pos
-- statement:
--   A positive coefficient determines its prefix face from the image point.  Hence two
--   barycentric-subdivision charts representing the same point have the same active prefix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L262-L301
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L262-L301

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

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixSet_eq_of_affineSubdivMap_eq_of_pos
    (n : Nat) (pi sigma : Equiv.Perm (Fin (n + 1)))
    (x y : Delta n)
    (hxy : affineSubdivMap n pi x = affineSubdivMap n sigma y)
    (r : Fin (n + 1)) (hr : 0 < x r) :
    prefixSet n pi r = prefixSet n sigma r := by sorry
