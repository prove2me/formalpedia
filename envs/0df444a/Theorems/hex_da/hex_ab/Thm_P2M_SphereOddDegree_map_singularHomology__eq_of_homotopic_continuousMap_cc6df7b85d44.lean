-- Prove2me | Theorems.hex_da.hex_ab.Thm_P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_continuousMap_cc6df7b85d44
-- name    : P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_continuousMap_cc6df7b85d44
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:47.912622+00:00
-- url     : https://prove2.me/theorems/daab586f-1d34-4acd-9589-6823e52af667
-- title:
--   P2 M Sphere Odd Degree map singular Homology  eq of homotopic continuous Map cc6df7b85d44: P2 M Sphere Odd Degree map singular Homology  eq of homotopic continuous Map cc6df7b85d44
-- statement:
--   **Homotopy invariance of singular homology (unconditional, `C(X, Y)` form).**
--   Homotopic continuous maps induce equal maps on integral singular homology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L50-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L50-L54

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_continuousMap_cc6df7b85d44
    {X Y : TopCat.{0}} {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (singularHomologyℤ n).map (TopCat.ofHom f)
      = (singularHomologyℤ n).map (TopCat.ofHom g) := by sorry

alias «SphereOddDegree».«map_singularHomologyℤ_eq_of_homotopic_continuousMap» := P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_continuousMap_cc6df7b85d44
