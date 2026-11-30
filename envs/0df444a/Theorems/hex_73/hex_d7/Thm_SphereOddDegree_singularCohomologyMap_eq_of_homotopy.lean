-- Prove2me | Theorems.hex_73.hex_d7.Thm_SphereOddDegree_singularCohomologyMap_eq_of_homotopy
-- name    : SphereOddDegree.singularCohomologyMap_eq_of_homotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:59.745476+00:00
-- url     : https://prove2.me/theorems/73d79d56-ef00-4649-8b2b-6845497a792e
-- title:
--   Sphere Odd Degree: singular Cohomology Map eq of homotopy
-- statement:
--   **Homotopy invariance of cohomology (topological homotopy form), unconditional.**
--
--   A topological homotopy between two `TopCat` maps `f, g : X ⟶ Y` induces equal
--   pullbacks on the `n`-th singular cohomology `Hⁿ(-; M)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L99-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L99-L106

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyMap_eq_of_homotopy
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    (singularCohomologyFunctor R M n).map f.op
      = (singularCohomologyFunctor R M n).map g.op := by sorry
