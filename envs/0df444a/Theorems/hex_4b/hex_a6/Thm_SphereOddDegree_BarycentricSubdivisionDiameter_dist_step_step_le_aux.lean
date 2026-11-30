-- Prove2me | Theorems.hex_4b.hex_a6.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_dist_step_step_le_aux
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.dist_step_step_le_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:38:50.505+00:00
-- url     : https://prove2.me/theorems/4ba63192-4c1e-5598-9a32-c4b5ac5c7b5e
-- title:
--   Barycentric Subdivision Diameter: dist step step le aux
-- statement:
--   The Barycentric Subdivision Diameter construction uses the dist step step le aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L121-L144
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L121-L144

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.dist_step_step_le_aux (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) (l l' : Fin (n + 1)) (hll : l ≤ l') :
    dist (stepVertices n V π l) (stepVertices n V π l')
      ≤ (l'.val : ℝ) / (l'.val + 1) * Metric.diam (Set.range V) := by sorry
