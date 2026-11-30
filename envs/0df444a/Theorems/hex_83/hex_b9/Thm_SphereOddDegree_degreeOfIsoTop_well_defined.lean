-- Prove2me | Theorems.hex_83.hex_b9.Thm_SphereOddDegree_degreeOfIsoTop_well_defined
-- name    : SphereOddDegree.degreeOfIsoTop_well_defined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:44.859228+00:00
-- url     : https://prove2.me/theorems/83b99571-ce4d-5e46-a17d-9cd6d73501b7
-- title:
--   Sphere Odd Degree: degree Of Iso Top well defined
-- statement:
--   **Choice independence** of the `TopCat`-degree: it does not depend on the
--   chosen identification `e`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L61-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreeAPIStrengthening.lean#L61-L72

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.degreeOfIsoTop_well_defined {n : ℕ} (e e' : SphereTopHomologyIso n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) :
    degreeOfIsoTop e g = degreeOfIsoTop e' g := by sorry
