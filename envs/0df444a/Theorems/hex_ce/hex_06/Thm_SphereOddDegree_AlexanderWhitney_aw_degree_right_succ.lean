-- Prove2me | Theorems.hex_ce.hex_06.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_right_succ
-- name    : SphereOddDegree.AlexanderWhitney.aw_degree_right_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:08.495291+00:00
-- url     : https://prove2.me/theorems/ce06141a-d29d-598d-9e1d-c0cd99c09685
-- title:
--   Alexander Whitney: aw degree right succ
-- statement:
--   Degree arithmetic for the *right* (back) coboundary term: incrementing the
--   back degree `q` raises the total `(p+q)`-degree by one. Here `p+(q+1)` (the
--   degree of `φ ⌣ δψ`) is **definitionally** `(p+q)+1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L92-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L92-L92

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.aw_degree_right_succ (p q : ℕ) : p + (q + 1) = p + q + 1 := by sorry
