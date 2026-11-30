-- Prove2me | Theorems.hex_84.hex_02.Thm_SphereOddDegree_singularCohomologyZMod2_map_eq_of_chainHomotopy
-- name    : SphereOddDegree.singularCohomologyZMod2_map_eq_of_chainHomotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:58.80732+00:00
-- url     : https://prove2.me/theorems/84025ca2-550e-5e30-bf52-c4ef174b9c62
-- title:
--   Sphere Odd Degree: singular Cohomology ZMod2 map eq of chain Homotopy
-- statement:
--   **`ZMod 2` cohomology consumer of a chain homotopy.** If the `ZMod 2`-singular
--   chain maps of `f, g` are chain-homotopic, the `ZMod 2`-cohomology pullbacks
--   agree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L132-L140
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L132-L140

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyZMod2_map_eq_of_chainHomotopy (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : Homotopy
          (((singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
              (ModuleCat.of (ZMod 2) (ZMod 2))).map f)
          (((singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj
              (ModuleCat.of (ZMod 2) (ZMod 2))).map g)) :
    (singularCohomologyZMod2 n).map f.op = (singularCohomologyZMod2 n).map g.op := by sorry
