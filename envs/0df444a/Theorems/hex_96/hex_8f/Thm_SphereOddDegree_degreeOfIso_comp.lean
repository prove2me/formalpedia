-- Prove2me | Theorems.hex_96.hex_8f.Thm_SphereOddDegree_degreeOfIso_comp
-- name    : SphereOddDegree.degreeOfIso_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:26.241251+00:00
-- url     : https://prove2.me/theorems/968fb0e9-b9f5-5493-9b38-33b5b97d5881
-- title:
--   Sphere Odd Degree: degree Of Iso comp
-- statement:
--   The degree is multiplicative under composition:
--   `degree (g ∘ f) = degree g * degree f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L181-L186
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L181-L186

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_comp {n : ℕ}
    (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    (f g : C(Sphere n, Sphere n)) :
    degreeOfIso e (g.comp f) = degreeOfIso e g * degreeOfIso e f := by sorry
