-- Prove2me | Theorems.hex_79.hex_cb.Thm_SphereOddDegree_degreePos_comp
-- name    : SphereOddDegree.degreePos_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:30:45.769637+00:00
-- url     : https://prove2.me/theorems/79cb1a6e-6b1b-55e5-b25e-e0e354d8de16
-- title:
--   Sphere Odd Degree: degree Pos comp
-- statement:
--   The degree is multiplicative: `degree (g ∘ f) = degree g * degree f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L51-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L51-L54

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreePos_comp (o : SphereOrientationPos) {n : ℕ} (hn : 1 ≤ n)
    (f g : C(Sphere n, Sphere n)) :
    degreePos o hn (g.comp f) = degreePos o hn g * degreePos o hn f := by sorry
