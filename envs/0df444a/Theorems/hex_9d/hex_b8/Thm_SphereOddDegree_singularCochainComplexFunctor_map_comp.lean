-- Prove2me | Theorems.hex_9d.hex_b8.Thm_SphereOddDegree_singularCochainComplexFunctor_map_comp
-- name    : SphereOddDegree.singularCochainComplexFunctor_map_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:53.256044+00:00
-- url     : https://prove2.me/theorems/9db85f4b-4942-4078-975b-348bb0f4c5e2
-- title:
--   Sphere Odd Degree: singular Cochain Complex Functor map comp
-- statement:
--   Functoriality: the singular cochain complex functor preserves composition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L137-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L137-L142

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularCochainComplexFunctor_map_comp (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) {X Y Z : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularCochainComplexFunctor R M).map (f ≫ g)
      = (singularCochainComplexFunctor R M).map f
          ≫ (singularCochainComplexFunctor R M).map g := by sorry
