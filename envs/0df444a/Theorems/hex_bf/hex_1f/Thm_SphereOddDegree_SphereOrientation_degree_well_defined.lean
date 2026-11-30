-- Prove2me | Theorems.hex_bf.hex_1f.Thm_SphereOddDegree_SphereOrientation_degree_well_defined
-- name    : SphereOddDegree.SphereOrientation.degree_well_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:38.148003+00:00
-- url     : https://prove2.me/theorems/bf1fa9c2-db89-5a4f-abb2-69f0f3abfc0d
-- title:
--   Sphere Orientation: degree well defined
-- statement:
--   **Choice independence.** Any two orientations assign the same degree, since the
--   relative degree is independent of the chosen identification.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L126-L128
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L126-L128

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_well_defined (o' : SphereOrientation) {n : ℕ}
    (f : C(Sphere n, Sphere n)) : o.degree f = o'.degree f := by sorry
