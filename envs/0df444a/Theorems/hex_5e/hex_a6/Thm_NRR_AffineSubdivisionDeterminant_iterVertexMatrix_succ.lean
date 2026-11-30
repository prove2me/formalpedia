-- Prove2me | Theorems.hex_5e.hex_a6.Thm_NRR_AffineSubdivisionDeterminant_iterVertexMatrix_succ
-- name    : NRR.AffineSubdivisionDeterminant.iterVertexMatrix_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:45.577544+00:00
-- url     : https://prove2.me/theorems/5ea6e4f6-fc8d-5935-a96d-a16f6cbbfde5
-- title:
--   Affine Subdivision Determinant: iter Vertex Matrix succ
-- statement:
--   Appending one subdivision step multiplies vertex matrices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L102-L143
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L102-L143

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

theorem NRR.AffineSubdivisionDeterminant.iterVertexMatrix_succ
    (n N : Nat) (rho : Fin (N + 1) → Equiv.Perm (Fin (n + 1))) :
    iterVertexMatrix n (N + 1) rho =
      iterVertexMatrix n N (fun i => rho i.castSucc) *
        stepVertexMatrix n (rho (Fin.last N)) := by sorry
