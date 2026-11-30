-- Prove2me | Theorems.hex_87.hex_74.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_eq_of_vertex_eq_on_support
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_eq_of_vertex_eq_on_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:43.278395+00:00
-- url     : https://prove2.me/theorems/87742d04-4087-58c6-ab1c-9740797f4a92
-- title:
--   Affine Barycentric Subdivision: affine Comp Map eq of vertex eq on support
-- statement:
--   Two iterated affine charts agree at a point if they agree at every active standard vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L498-L521
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L498-L521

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_eq_of_vertex_eq_on_support
    (n N : Nat)
    (rho sigma : Fin N → Equiv.Perm (Fin (n + 1)))
    (z : Delta n)
    (hvertex : ∀ i : Fin (n + 1), z i ≠ 0 →
      affineCompMap n N rho (stdSimplex.vertex (S := Real) i) =
        affineCompMap n N sigma (stdSimplex.vertex (S := Real) i)) :
    affineCompMap n N rho z = affineCompMap n N sigma z := by sorry
