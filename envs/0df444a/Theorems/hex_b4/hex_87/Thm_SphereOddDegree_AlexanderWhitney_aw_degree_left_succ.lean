-- Prove2me | Theorems.hex_b4.hex_87.Thm_SphereOddDegree_AlexanderWhitney_aw_degree_left_succ
-- name    : SphereOddDegree.AlexanderWhitney.aw_degree_left_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:16.827668+00:00
-- url     : https://prove2.me/theorems/b48731eb-f7b2-4604-bd0b-7ed6684d9af9
-- title:
--   Alexander Whitney: aw degree left succ
-- statement:
--   Degree arithmetic for the *left* (front) coboundary term: incrementing the
--   front degree `p` raises the total `(p+q)`-degree by one. Stated as `p+1+q`
--   (the degree of `δφ ⌣ ψ`) equals `(p+q)+1` (the degree of `δ(φ ⌣ ψ)`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L87-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean#L87-L87

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.aw_degree_left_succ (p q : ℕ) : p + 1 + q = p + q + 1 := by sorry
