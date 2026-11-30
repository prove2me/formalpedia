-- Prove2me | Theorems.hex_b8.hex_e7.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_strict_drop
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_strict_drop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:03.479312+00:00
-- url     : https://prove2.me/theorems/b8e7863d-456c-5456-be13-f5c3a2c0a290
-- title:
--   Affine Barycentric Subdivision: affine Subdiv Map perm strict drop
-- statement:
--   A positive nonfinal source coefficient produces a strict coordinate cut.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L134-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L134-L141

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_strict_drop
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r : Fin n) (hr : 0 < x r.castSucc) :
    affineSubdivMap n pi x (pi r.succ) <
      affineSubdivMap n pi x (pi r.castSucc) := by sorry
