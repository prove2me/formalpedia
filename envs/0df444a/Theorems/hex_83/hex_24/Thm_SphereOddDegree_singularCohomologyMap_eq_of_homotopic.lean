-- Prove2me | Theorems.hex_83.hex_24.Thm_SphereOddDegree_singularCohomologyMap_eq_of_homotopic
-- name    : SphereOddDegree.singularCohomologyMap_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:56.767049+00:00
-- url     : https://prove2.me/theorems/8324c431-cc17-448e-a4ac-b5e4ecd7b4f7
-- title:
--   Sphere Odd Degree: singular Cohomology Map eq of homotopic
-- statement:
--   **Homotopy invariance of cohomology (`Homotopic` form), unconditional.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L109-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L109-L116

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyMap_eq_of_homotopic
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (singularCohomologyFunctor R M n).map f.op
      = (singularCohomologyFunctor R M n).map g.op := by sorry
