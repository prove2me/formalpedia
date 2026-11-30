-- Prove2me | Theorems.hex_a6.hex_9d.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_comp
-- name    : SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:38.238472+00:00
-- url     : https://prove2.me/theorems/a69dab6b-d199-4a2b-b4d3-155d314a60a3
-- title:
--   Alexander Whitney: singular Chain Tensor Square Map comp
-- statement:
--   Functoriality: the chain tensor-square pushforward preserves composition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L260-L266
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L260-L266

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_comp (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularChainTensorSquareMap R M (f ≫ g)
      = singularChainTensorSquareMap R M f ≫ singularChainTensorSquareMap R M g := by sorry
