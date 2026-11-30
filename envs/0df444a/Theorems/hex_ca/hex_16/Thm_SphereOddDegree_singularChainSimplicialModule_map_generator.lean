-- Prove2me | Theorems.hex_ca.hex_16.Thm_SphereOddDegree_singularChainSimplicialModule_map_generator
-- name    : SphereOddDegree.singularChainSimplicialModule_map_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:31:22.778203+00:00
-- url     : https://prove2.me/theorems/ca16ea22-40ae-5b16-88de-d5d162f906a5
-- title:
--   Sphere Odd Degree: singular Chain Simplicial Module map generator
-- statement:
--   A morphism in `SimplexCategoryᵒᵖ` acts on the singular chain simplicial module
--   by sending a basis generator to the basis generator at the restricted simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L60-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean#L60-L75

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.singularChainSimplicialModule_map_generator (R : Type) [CommRing R] (X : TopCat.{0})
    (m m' : ℕ) (g : (Opposite.op (⦋m'⦌ : SimplexCategory)) ⟶ Opposite.op ⦋m⦌)
    (σ : singularSimplices X m') :
    ((singularChainSimplicialModule R X).map g).hom
      ((Limits.Sigma.ι (fun (_ : singularSimplices X m') => ModuleCat.of R R) σ).hom (1 : R))
    = (Limits.Sigma.ι (fun (_ : singularSimplices X m) => ModuleCat.of R R)
        ((TopCat.toSSet.obj X).map g σ)).hom (1 : R) := by sorry
