-- Prove2me | Theorems.hex_54.hex_8f.Thm_P2M_SphereOddDegree_singularHomology__map_eq_postcomp_a5d14aef8a93
-- name    : P2M_SphereOddDegree_singularHomology__map_eq_postcomp_a5d14aef8a93
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:24:26.531126+00:00
-- url     : https://prove2.me/theorems/548f7ac7-2162-4edb-993e-923e996a9371
-- title:
--   P2 M Sphere Odd Degree singular Homology  map eq postcomp a5d14aef8a93: P2 M Sphere Odd Degree singular Homology  map eq postcomp a5d14aef8a93
-- statement:
--   **Homology naturality (postcomposition).** If the singular chain maps of
--   `f, g : X ⟶ Y` are chain-homotopic, then for any `h : Y ⟶ Z` the induced maps of
--   `f ≫ h` and `g ≫ h` on the `n`-th integral singular homology are equal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvarianceWrappers.lean#L53-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvarianceWrappers.lean#L53-L56

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
variable {X Y Z : TopCat.{0}}

theorem P2M_SphereOddDegree_singularHomology__map_eq_postcomp_a5d14aef8a93 (h : Y ⟶ Z) {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) (n : ℕ) :
    (singularHomologyℤ n).map (f ≫ h) = (singularHomologyℤ n).map (g ≫ h) := by sorry

alias «SphereOddDegree».«singularHomologyℤ_map_eq_postcomp» := P2M_SphereOddDegree_singularHomology__map_eq_postcomp_a5d14aef8a93
