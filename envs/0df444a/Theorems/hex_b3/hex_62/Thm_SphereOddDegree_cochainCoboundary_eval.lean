-- Prove2me | Theorems.hex_b3.hex_62.Thm_SphereOddDegree_cochainCoboundary_eval
-- name    : SphereOddDegree.cochainCoboundary_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:16.426231+00:00
-- url     : https://prove2.me/theorems/b362c8a7-178e-5813-8e1a-b2a5ddbfc7d3
-- title:
--   Sphere Odd Degree: cochain Coboundary eval
-- statement:
--   **Coboundary evaluation formula.** The coboundary `δφ` of a `p`-cochain `φ`,
--   evaluated on a `(p+1)`-simplex `σ`, is the alternating sum of `φ` over the
--   boundary faces: `(δφ)(σ) = Σ_i (-1)^i φ(d_i σ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L100-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L100-L127

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCoboundary_eval (R : Type) [CommRing R] (Z : TopCat.{0}) (n : ℕ)
    (φ : singularCochainGroup R Z n) (σ : singularSimplices Z (n + 1)) :
    cochainEval (n + 1) (cochainCoboundary R Z n φ) σ
      = ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * cochainEval n φ (faceSimplex Z n i σ) := by sorry
