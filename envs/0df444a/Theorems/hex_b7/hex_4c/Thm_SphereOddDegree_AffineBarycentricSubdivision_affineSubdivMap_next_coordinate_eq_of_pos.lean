-- Prove2me | Theorems.hex_b7.hex_4c.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_next_coordinate_eq_of_pos
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_next_coordinate_eq_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:16.513135+00:00
-- url     : https://prove2.me/theorems/b74c8eb3-002f-53e5-8dd9-7adf26f56cf7
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map next coordinate eq of pos
-- statement:
--   The first coordinate after an active nonfinal cut is also permutation-independent.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L344-L384
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L344-L384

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_next_coordinate_eq_of_pos
    (n : Nat) (pi sigma : Equiv.Perm (Fin (n + 1)))
    (x y : Delta n)
    (hxy : affineSubdivMap n pi x = affineSubdivMap n sigma y)
    (r : Fin n) (hr : 0 < x r.castSucc) :
    affineSubdivMap n pi x (pi r.succ) =
      affineSubdivMap n sigma y (sigma r.succ) := by sorry
