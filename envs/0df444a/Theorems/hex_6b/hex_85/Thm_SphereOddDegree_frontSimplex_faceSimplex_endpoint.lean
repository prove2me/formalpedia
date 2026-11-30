-- Prove2me | Theorems.hex_6b.hex_85.Thm_SphereOddDegree_frontSimplex_faceSimplex_endpoint
-- name    : SphereOddDegree.frontSimplex_faceSimplex_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:49:21.60713+00:00
-- url     : https://prove2.me/theorems/6b859f12-caf7-49bd-b943-bb421730b8c5
-- title:
--   Sphere Odd Degree: front Simplex face Simplex endpoint
-- statement:
--   **Front endpoint identity (simplex level).** The top boundary face of the
--   front `(p+1)`-face of the cast simplex recovers the front `p`-face of `σ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L205-L211
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L205-L211

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.frontSimplex_faceSimplex_endpoint (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    faceSimplex X p (Fin.last (p + 1)) (frontSimplex X (p + 1) q (awCastSimplex X p q σ))
      = frontSimplex X p (q + 1) σ := by sorry
