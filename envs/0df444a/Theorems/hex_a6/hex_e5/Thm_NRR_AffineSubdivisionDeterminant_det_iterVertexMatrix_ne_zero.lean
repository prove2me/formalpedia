-- Prove2me | Theorems.hex_a6.hex_e5.Thm_NRR_AffineSubdivisionDeterminant_det_iterVertexMatrix_ne_zero
-- name    : NRR.AffineSubdivisionDeterminant.det_iterVertexMatrix_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:01.561529+00:00
-- url     : https://prove2.me/theorems/a6e5e5c0-4dca-5941-bfb2-edf87e08bdd8
-- title:
--   Affine Subdivision Determinant: det iter Vertex Matrix ne zero
-- statement:
--   Every iterated subdivision simplex is nondegenerate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L146-L153
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L146-L153

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
set_option autoImplicit true
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open NRR
open NRR.AffineSubdivisionDeterminant
set_option linter.deprecated false

theorem NRR.AffineSubdivisionDeterminant.det_iterVertexMatrix_ne_zero
    (n N : Nat) (rho : Fin N → Equiv.Perm (Fin (n + 1))) :
    Matrix.det (iterVertexMatrix n N rho) ≠ 0 := by sorry
