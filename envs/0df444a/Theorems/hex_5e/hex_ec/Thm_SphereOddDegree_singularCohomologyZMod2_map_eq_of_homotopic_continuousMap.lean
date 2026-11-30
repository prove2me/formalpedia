-- Prove2me | Theorems.hex_5e.hex_ec.Thm_SphereOddDegree_singularCohomologyZMod2_map_eq_of_homotopic_continuousMap
-- name    : SphereOddDegree.singularCohomologyZMod2_map_eq_of_homotopic_continuousMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:27.41755+00:00
-- url     : https://prove2.me/theorems/5eec088e-3803-4167-a621-19e4b5686a10
-- title:
--   Sphere Odd Degree: singular Cohomology ZMod2 map eq of homotopic continuous Map
-- statement:
--   **`ZMod 2` homotopy invariance (`C(X, Y)` interface), unconditional.** Two
--   homotopic continuous maps `f, g : C(X, Y)` induce equal pullbacks on the `ZMod 2`
--   singular cohomology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L152-L158
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L152-L158

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyZMod2_map_eq_of_homotopic_continuousMap (n : ℕ)
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) :
    (singularCohomologyZMod2 n).map (TopCat.ofHom f).op
      = (singularCohomologyZMod2 n).map (TopCat.ofHom g).op := by sorry
