-- Prove2me | Theorems.hex_82.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdiv_vertexInterpolation_eq_of_map_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_vertexInterpolation_eq_of_map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:36:34.81481+00:00
-- url     : https://prove2.me/theorems/82faadcc-c290-494a-921d-3c32e5f169e7
-- title:
--   Affine Barycentric Subdivision: affine Subdiv vertex Interpolation eq of map eq
-- statement:
--   One-step affine interpolation of arbitrary globally assigned vertex values agrees on overlap.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L421-L447
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L421-L447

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_vertexInterpolation_eq_of_map_eq
    {E : Type*} [AddCommMonoid E] [Module Real E]
    (n : Nat) (pi sigma : Equiv.Perm (Fin (n + 1)))
    (x y : Delta n)
    (hxy : affineSubdivMap n pi x = affineSubdivMap n sigma y)
    (V : Delta n → E) :
    (∑ r : Fin (n + 1), x r • V (prefixBarycenter n pi r)) =
      ∑ r : Fin (n + 1), y r • V (prefixBarycenter n sigma r) := by sorry
