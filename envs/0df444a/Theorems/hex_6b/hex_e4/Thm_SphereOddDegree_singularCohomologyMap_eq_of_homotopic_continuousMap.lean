-- Prove2me | Theorems.hex_6b.hex_e4.Thm_SphereOddDegree_singularCohomologyMap_eq_of_homotopic_continuousMap
-- name    : SphereOddDegree.singularCohomologyMap_eq_of_homotopic_continuousMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:01.607462+00:00
-- url     : https://prove2.me/theorems/6be4309b-5564-4cd3-95d6-6ffc5396a6f9
-- title:
--   Sphere Odd Degree: singular Cohomology Map eq of homotopic continuous Map
-- statement:
--   **Homotopy invariance of cohomology (`C(X, Y)` interface), unconditional.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L119-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L119-L125

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyMap_eq_of_homotopic_continuousMap
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) :
    (singularCohomologyFunctor R M n).map (TopCat.ofHom f).op
      = (singularCohomologyFunctor R M n).map (TopCat.ofHom g).op := by sorry
