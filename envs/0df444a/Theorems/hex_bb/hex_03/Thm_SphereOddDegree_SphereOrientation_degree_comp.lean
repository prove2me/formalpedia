-- Prove2me | Theorems.hex_bb.hex_03.Thm_SphereOddDegree_SphereOrientation_degree_comp
-- name    : SphereOddDegree.SphereOrientation.degree_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:37.568404+00:00
-- url     : https://prove2.me/theorems/bb03d5c3-b430-5278-8f08-edf837984c32
-- title:
--   Sphere Orientation: degree comp
-- statement:
--   The degree is multiplicative: `degree (g ∘ f) = degree g * degree f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L120-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomology.lean#L120-L122

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_e8.hex_19.Def_NRR_OddSphereDegree_RPnLowDimensional
import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree
open SphereOddDegree.SphereOrientation
variable (o : SphereOrientation)

theorem SphereOddDegree.SphereOrientation.degree_comp {n : ℕ} (f g : C(Sphere n, Sphere n)) :
    o.degree (g.comp f) = o.degree g * o.degree f := by sorry
