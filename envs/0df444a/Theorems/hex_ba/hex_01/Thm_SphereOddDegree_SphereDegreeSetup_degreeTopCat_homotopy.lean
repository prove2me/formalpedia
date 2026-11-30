-- Prove2me | Theorems.hex_ba.hex_01.Thm_SphereOddDegree_SphereDegreeSetup_degreeTopCat_homotopy
-- name    : SphereOddDegree.SphereDegreeSetup.degreeTopCat_homotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:27.041151+00:00
-- url     : https://prove2.me/theorems/ba014600-0472-5ef7-bdf5-321e0c2bbdc1
-- title:
--   Sphere Degree Setup: degree Top Cat homotopy
-- statement:
--   **Homotopy invariance of the `TopCat`-degree — unconditional given the setup.**
--   Self-morphisms with homotopic underlying maps have equal `TopCat`-degree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L113-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/UnconditionalDegree.lean#L113-L117

import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.SphereDegreeSetup
variable (S : SphereDegreeSetup)

theorem SphereOddDegree.SphereDegreeSetup.degreeTopCat_homotopy {n : ℕ} (hn : 1 ≤ n)
    {g h : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n}
    (H : ContinuousMap.Homotopic g.hom h.hom) :
    S.degreeTopCat hn g = S.degreeTopCat hn h := by sorry
