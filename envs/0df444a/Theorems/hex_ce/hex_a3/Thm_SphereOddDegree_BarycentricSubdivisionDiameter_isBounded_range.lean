-- Prove2me | Theorems.hex_ce.hex_a3.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_isBounded_range
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.isBounded_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:37:03.526125+00:00
-- url     : https://prove2.me/theorems/cea31721-32aa-5694-a5c8-d59465adf426
-- title:
--   Barycentric Subdivision Diameter: is Bounded range
-- statement:
--   The range of any vertex tuple over `Fin (n+1)` is bounded.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L87-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L87-L89

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.isBounded_range (n : ℕ) (V : Fin (n + 1) → E) :
    Bornology.IsBounded (Set.range V) := by sorry
