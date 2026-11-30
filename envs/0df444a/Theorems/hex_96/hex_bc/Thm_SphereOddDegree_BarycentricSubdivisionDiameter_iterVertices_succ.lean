-- Prove2me | Theorems.hex_96.hex_bc.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_succ
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:48:09.248878+00:00
-- url     : https://prove2.me/theorems/96bc7370-6555-4fa0-aa62-993d38966c70
-- title:
--   Barycentric Subdivision Diameter: iter Vertices succ
-- statement:
--   The Barycentric Subdivision Diameter construction uses the iter Vertices succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L177-L181
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L177-L181

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_succ (n N : ℕ)
    (πs : Fin (N + 1) → Equiv.Perm (Fin (n + 1))) (V : Fin (n + 1) → E) :
    iterVertices n (N + 1) πs V
      = stepVertices n (iterVertices n N (fun i => πs i.castSucc) V) (πs (Fin.last N)) := by sorry
