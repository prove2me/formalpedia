-- Prove2me | Theorems.hex_8e.hex_2c.Thm_SphereOddDegree_oddMap_degree_odd_of_top_class_comparison
-- name    : SphereOddDegree.oddMap_degree_odd_of_top_class_comparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:10:36.07747+00:00
-- url     : https://prove2.me/theorems/8e2c2282-cd56-55ac-afd4-b796e73cba4a
-- title:
--   Sphere Odd Degree: odd Map degree odd of top class comparison
-- statement:
--   **Conditional oddness of the degree from the top class.** The `Odd` phrasing
--   of `oddMap_degree_mod_two_eq_one_of_top_class_comparison`, obtained through the
--   parity bridge `degreeOfIso_intCast_zmodTwo_eq_one_iff_odd`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L83-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L83-L92

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_of_top_class_comparison {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (a : rpCohomology n n)
    (hfix : inducedOnRPPullback f hf n a = a)
    (hne : projPullback n n a ≠ 0)
    (hcmp : spherePullback f n (projPullback n n a) = projPullback n n a →
            projPullback n n a ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) := by sorry
