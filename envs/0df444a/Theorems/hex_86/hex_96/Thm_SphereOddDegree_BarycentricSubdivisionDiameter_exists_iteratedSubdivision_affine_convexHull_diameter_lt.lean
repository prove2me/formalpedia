-- Prove2me | Theorems.hex_86.hex_96.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_exists_iteratedSubdivision_affine_convexHull_diameter_lt
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.exists_iteratedSubdivision_affine_convexHull_diameter_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:15.93593+00:00
-- url     : https://prove2.me/theorems/86961db4-9fd2-59ce-be71-3878c14cc84c
-- title:
--   Barycentric Subdivision Diameter: exists iterated Subdivision affine convex Hull diameter lt
-- statement:
--   Convex-hull form of the theorem: the *geometric* affine sub-simplex (the
--   convex hull of the vertex tuple) has diameter `< ε` after enough subdivisions.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L231-L236
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L231-L236

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter

theorem SphereOddDegree.BarycentricSubdivisionDiameter.exists_iteratedSubdivision_affine_convexHull_diameter_lt (n : ℕ) (eps : ℝ)
    (heps : 0 < eps) :
    ∃ N : ℕ, ∀ (πs : Fin N → Equiv.Perm (Fin (n + 1))),
      Metric.diam (convexHull ℝ (Set.range (iterVertices n N πs (stdVerts n)))) < eps := by sorry
