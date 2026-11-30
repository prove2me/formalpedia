-- Prove2me | Theorems.hex_93.hex_31.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineComp_vertexInterpolation_eq_of_map_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineComp_vertexInterpolation_eq_of_map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:36:47.99073+00:00
-- url     : https://prove2.me/theorems/9331cb42-46aa-5116-aeaf-16766f5caac3
-- title:
--   Affine Barycentric Subdivision: affine Comp vertex Interpolation eq of map eq
-- statement:
--   Iterated affine interpolation of arbitrary globally assigned subdivision-vertex values agrees
--   on every overlap of iterated barycentric-subdivision top simplices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L605-L634
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L605-L634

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineComp_vertexInterpolation_eq_of_map_eq
    {E : Type*} [AddCommMonoid E] [Module Real E]
    (n N : Nat)
    (rho sigma : Fin N → Equiv.Perm (Fin (n + 1)))
    (x y : Delta n)
    (hxy : affineCompMap n N rho x = affineCompMap n N sigma y)
    (V : Delta n → E) :
    (∑ r : Fin (n + 1), x r •
        V (affineCompMap n N rho (stdSimplex.vertex (S := Real) r))) =
      ∑ r : Fin (n + 1), y r •
        V (affineCompMap n N sigma (stdSimplex.vertex (S := Real) r)) := by sorry
