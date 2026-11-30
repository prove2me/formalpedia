-- Prove2me | Theorems.hex_55.hex_cf.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_dist_step_step_le
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.dist_step_step_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:46:49.644117+00:00
-- url     : https://prove2.me/theorems/55cfff29-7b3c-4f18-92f0-ab1ef8d64100
-- title:
--   Barycentric Subdivision Diameter: dist step step le
-- statement:
--   The Barycentric Subdivision Diameter construction uses the dist step step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L146-L156
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L146-L156

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.dist_step_step_le (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) (l l' : Fin (n + 1)) :
    dist (stepVertices n V π l) (stepVertices n V π l')
      ≤ contractionFactor n * Metric.diam (Set.range V) := by sorry
