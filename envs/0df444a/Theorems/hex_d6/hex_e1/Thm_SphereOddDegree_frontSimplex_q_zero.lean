-- Prove2me | Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
-- name    : SphereOddDegree.frontSimplex_q_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:45:20.965846+00:00
-- url     : https://prove2.me/theorems/d6e1c009-10c1-41d1-a580-59058b3d6b7c
-- title:
--   Sphere Odd Degree: front Simplex q zero
-- statement:
--   The front `p`-face inclusion with empty back part is the identity, so the front
--   `p`-face of a `p`-simplex is the simplex itself.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L242-L251
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L242-L251

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.frontSimplex_q_zero {Z : TopCat.{0}} (p : ℕ)
    (σ : singularSimplices Z (p + 0)) :
    frontSimplex Z p 0 σ = σ := by sorry
