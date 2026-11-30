-- Prove2me | Theorems.hex_a0.hex_2e.Thm_SphereOddDegree_degreeOfIso_eq_of_homotopic_unconditional
-- name    : SphereOddDegree.degreeOfIso_eq_of_homotopic_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:07.2689+00:00
-- url     : https://prove2.me/theorems/a02ebdaa-7c1b-51f8-9789-6be3c6099ad0
-- title:
--   Sphere Odd Degree: degree Of Iso eq of homotopic unconditional
-- statement:
--   **Homotopy invariance of the degree (unconditional).**
--   Homotopic self-maps of `Sphere n` have equal degree relative to any chosen
--   identification `e : Hₙ(Sⁿ; ℤ) ≅ ℤ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/DegreeHomotopyInvariance.lean#L29-L33
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/DegreeHomotopyInvariance.lean#L29-L33

import Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_eq_of_homotopic_unconditional
    {n : ℕ} (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    {f g : C(Sphere n, Sphere n)} (h : ContinuousMap.Homotopic f g) :
    degreeOfIso e f = degreeOfIso e g := by sorry
