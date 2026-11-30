-- Prove2me | Theorems.hex_5c.hex_57.Thm_SphereOddDegree_singularCohomologyFunctor_map_congr
-- name    : SphereOddDegree.singularCohomologyFunctor_map_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:45.050497+00:00
-- url     : https://prove2.me/theorems/5c5763db-942c-47ca-b5b8-04aee46842b9
-- title:
--   Sphere Odd Degree: singular Cohomology Functor map congr
-- statement:
--   Congruence: equal morphisms induce equal maps on singular cohomology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L122-L127
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L122-L127

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularCohomologyFunctor_map_congr (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) {X Y : TopCat.{0}ᵒᵖ} {f g : X ⟶ Y}
    (h : f = g) :
    (singularCohomologyFunctor R M n).map f
      = (singularCohomologyFunctor R M n).map g := by sorry
