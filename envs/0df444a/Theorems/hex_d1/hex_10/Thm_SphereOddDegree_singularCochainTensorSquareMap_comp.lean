-- Prove2me | Theorems.hex_d1.hex_10.Thm_SphereOddDegree_singularCochainTensorSquareMap_comp
-- name    : SphereOddDegree.singularCochainTensorSquareMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:47.068222+00:00
-- url     : https://prove2.me/theorems/d1107b71-513a-450c-9f60-7af818975eb9
-- title:
--   Sphere Odd Degree: singular Cochain Tensor Square Map comp
-- statement:
--   Functoriality: the cochain tensor-square pullback preserves composition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductScaffolding.lean#L119-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductScaffolding.lean#L119-L125

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
set_option autoImplicit true
open CategoryTheory MonoidalCategory Limits
open SphereOddDegree

theorem SphereOddDegree.singularCochainTensorSquareMap_comp (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) {X Y Z : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularCochainTensorSquareMap R M (f ≫ g)
      = singularCochainTensorSquareMap R M f ≫ singularCochainTensorSquareMap R M g := by sorry
