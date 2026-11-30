-- Prove2me | Theorems.hex_b0.hex_e4.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_stepVertices_diam_le
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.stepVertices_diam_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:47:13.083842+00:00
-- url     : https://prove2.me/theorems/b0e4a60b-0617-413c-97ac-18297225487e
-- title:
--   Barycentric Subdivision Diameter: step Vertices diam le
-- statement:
--   The Barycentric Subdivision Diameter construction uses the step Vertices diam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L158-L165
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L158-L165

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.stepVertices_diam_le (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) :
    Metric.diam (Set.range (stepVertices n V π))
      ≤ contractionFactor n * Metric.diam (Set.range V) := by sorry
