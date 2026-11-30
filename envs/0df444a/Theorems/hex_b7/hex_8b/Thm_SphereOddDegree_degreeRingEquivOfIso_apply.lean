-- Prove2me | Theorems.hex_b7.hex_8b.Thm_SphereOddDegree_degreeRingEquivOfIso_apply
-- name    : SphereOddDegree.degreeRingEquivOfIso_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:32.873184+00:00
-- url     : https://prove2.me/theorems/b78b68e2-a02f-4bcc-a1fc-29d0037457a3
-- title:
--   Sphere Odd Degree: degree Ring Equiv Of Iso apply
-- statement:
--   The ring equivalence `degreeRingEquivOfIso` acts as `degreeRingHomOfIso` on elements.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L157-L159
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L157-L159

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeRingEquivOfIso_apply (M : ModuleCat.{0} ℤ)
    (e : M ≅ ModuleCat.of ℤ ℤ) (a : End M) :
    degreeRingEquivOfIso M e a = degreeRingHomOfIso M e a := by sorry

attribute [defeq] SphereOddDegree.degreeRingEquivOfIso_apply
