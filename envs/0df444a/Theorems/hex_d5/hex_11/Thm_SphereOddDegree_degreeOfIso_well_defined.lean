-- Prove2me | Theorems.hex_d5.hex_11.Thm_SphereOddDegree_degreeOfIso_well_defined
-- name    : SphereOddDegree.degreeOfIso_well_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:53.947676+00:00
-- url     : https://prove2.me/theorems/d5113c8d-7f51-432d-affe-62d676137b9d
-- title:
--   Sphere Odd Degree: degree Of Iso well defined
-- statement:
--   **Choice independence.** The relative degree does not depend on the chosen
--   identification `e : Hₙ(Sⁿ; ℤ) ≅ ℤ`: any two choices give the same integer. This is
--   because every component of `degreeRingHomOfIso` is a ring isomorphism, so the
--   extracted scalar is read off the intrinsic ring `End M`, and any two ring
--   homomorphisms `ℤ →+* ℤ` agree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L193-L205
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean#L193-L205

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_well_defined {n : ℕ}
    (e e' : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    (f : C(Sphere n, Sphere n)) :
    degreeOfIso e f = degreeOfIso e' f := by sorry
