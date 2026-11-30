-- Prove2me | Theorems.hex_59.hex_e7.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic_continuousMap
-- name    : SphereOddDegree.singularHomologyMap_eq_of_homotopic_continuousMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:05:14.012882+00:00
-- url     : https://prove2.me/theorems/59e7268b-688c-4833-8af2-78f9969b9750
-- title:
--   Sphere Odd Degree: singular Homology Map eq of homotopic continuous Map
-- statement:
--   **Conditional homotopy invariance (`C(X, Y)` interface).**
--
--   Assuming the prism operator, two homotopic continuous maps `f, g : C(X, Y)`
--   between topological spaces underlying `TopCat` objects induce equal maps on the
--   `n`-th integral singular homology (after the canonical `TopCat.ofHom`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L64-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L64-L70

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularHomologyMap_eq_of_homotopic_continuousMap
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (singularHomologyℤ n).map (TopCat.ofHom f)
      = (singularHomologyℤ n).map (TopCat.ofHom g) := by sorry
