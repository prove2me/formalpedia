-- Prove2me | Theorems.hex_64.hex_66.Thm_P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_52a0c0446d8a
-- name    : P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_52a0c0446d8a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:31.078669+00:00
-- url     : https://prove2.me/theorems/6466ccd1-a598-5159-97dc-aa93fcb2fff1
-- title:
--   P2 M Sphere Odd Degree map singular Homology  eq of homotopic 52a0c0446d8a: P2 M Sphere Odd Degree map singular Homology  eq of homotopic 52a0c0446d8a
-- statement:
--   **Homotopy invariance of singular homology (unconditional, `Homotopic` form).**
--   Homotopic `TopCat` maps induce equal maps on integral singular homology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L43-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyHomotopyInvariance.lean#L43-L46

import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_52a0c0446d8a
    {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by sorry

alias «SphereOddDegree».«map_singularHomologyℤ_eq_of_homotopic» := P2M_SphereOddDegree_map_singularHomology__eq_of_homotopic_52a0c0446d8a
