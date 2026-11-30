-- Prove2me | Theorems.hex_95.hex_f5.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_diam_range_stdVerts_le_one
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.diam_range_stdVerts_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:49:38.952913+00:00
-- url     : https://prove2.me/theorems/95f5c3f6-56c1-4565-8469-15d34a008345
-- title:
--   Barycentric Subdivision Diameter: diam range std Verts le one
-- statement:
--   The Barycentric Subdivision Diameter construction uses the diam range std Verts le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L208-L214
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L208-L214

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter

theorem SphereOddDegree.BarycentricSubdivisionDiameter.diam_range_stdVerts_le_one (n : ℕ) :
    Metric.diam (Set.range (stdVerts n)) ≤ 1 := by sorry
