-- Prove2me | Theorems.hex_c2.hex_cc.Thm_P2M_SphereOddDegree_map_singularHomology__eq_of_homotopy_238ed650d2de
-- name    : P2M_SphereOddDegree_map_singularHomology__eq_of_homotopy_238ed650d2de
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:26.460048+00:00
-- url     : https://prove2.me/theorems/c2cc45e7-e5cc-44ea-b414-ca68d449e6c2
-- title:
--   P2 M Sphere Odd Degree map singular Homology  eq of homotopy 238ed650d2de: P2 M Sphere Odd Degree map singular Homology  eq of homotopy 238ed650d2de
-- statement:
--   **Homotopy invariance of singular homology (unconditional, `TopCat` form).**
--   A topological homotopy between `f, g : X ⟶ Y` induces equal maps on the `n`-th
--   integral singular homology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L36-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L36-L39

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_map_singularHomology__eq_of_homotopy_238ed650d2de
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : ContinuousMap.Homotopy f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by sorry

alias «SphereOddDegree».«map_singularHomologyℤ_eq_of_homotopy» := P2M_SphereOddDegree_map_singularHomology__eq_of_homotopy_238ed650d2de
