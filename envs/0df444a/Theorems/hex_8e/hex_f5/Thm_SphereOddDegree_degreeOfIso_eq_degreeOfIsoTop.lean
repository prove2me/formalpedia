-- Prove2me | Theorems.hex_8e.hex_f5.Thm_SphereOddDegree_degreeOfIso_eq_degreeOfIsoTop
-- name    : SphereOddDegree.degreeOfIso_eq_degreeOfIsoTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:42.18686+00:00
-- url     : https://prove2.me/theorems/8ef5ef89-97d7-5690-a961-e88ba08d793d
-- title:
--   Sphere Odd Degree: degree Of Iso eq degree Of Iso Top
-- statement:
--   **Compatibility with the raw `Sphere n` degree.** The conditional degree
--   `degreeOfIso e f` is exactly the `TopCat`-degree of the model transport of `f`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L55-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L55-L57

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_eq_degreeOfIsoTop {n : ℕ} (e : SphereTopHomologyIso n)
    (f : C(Sphere n, Sphere n)) :
    degreeOfIso e f = degreeOfIsoTop e (toTopCatSphereSelfMap f) := by sorry
