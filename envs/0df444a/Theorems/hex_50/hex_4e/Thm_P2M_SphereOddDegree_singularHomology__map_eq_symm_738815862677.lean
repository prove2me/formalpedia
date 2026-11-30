-- Prove2me | Theorems.hex_50.hex_4e.Thm_P2M_SphereOddDegree_singularHomology__map_eq_symm_738815862677
-- name    : P2M_SphereOddDegree_singularHomology__map_eq_symm_738815862677
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:53:48.067224+00:00
-- url     : https://prove2.me/theorems/504e4f4a-4a5c-40f1-a58f-6bd6ca9de104
-- title:
--   P2 M Sphere Odd Degree singular Homology  map eq symm 738815862677: P2 M Sphere Odd Degree singular Homology  map eq symm 738815862677
-- statement:
--   **Symmetry of the consumer.** The equality on singular homology produced by a
--   chain homotopy is symmetric: a chain homotopy between the singular chain maps of
--   `f` and `g` gives the same homology equality read in either direction (via
--   `Homotopy.symm`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvarianceWrappers.lean#L62-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvarianceWrappers.lean#L62-L65

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
variable {X Y Z : TopCat.{0}}

theorem P2M_SphereOddDegree_singularHomology__map_eq_symm_738815862677 {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map g = (singularHomologyℤ n).map f := by sorry

alias «SphereOddDegree».«singularHomologyℤ_map_eq_symm» := P2M_SphereOddDegree_singularHomology__map_eq_symm_738815862677
