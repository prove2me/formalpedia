-- Prove2me | Theorems.hex_60.hex_92.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_apply
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:50.510207+00:00
-- url     : https://prove2.me/theorems/60922e3a-bbab-5f4d-8272-174f14b1f5d5
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter apply
-- statement:
--   Coordinate formula for a prefix barycenter at an arbitrary ambient vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L213-L226
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L213-L226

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

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_apply
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (r j : Fin (n + 1)) :
    prefixBarycenter n pi r j =
      if j ∈ prefixSet n pi r then (r.1 + 1 : Real)⁻¹ else 0 := by sorry
