-- Prove2me | Theorems.hex_5f.hex_33.Thm_SphereOddDegree_oddMap_degreePos_odd_of_monodromyFunctional
-- name    : SphereOddDegree.oddMap_degreePos_odd_of_monodromyFunctional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:37:59.329892+00:00
-- url     : https://prove2.me/theorems/5f33dba2-d421-4eb0-be79-d50205d31d49
-- title:
--   Sphere Odd Degree: odd Map degree Pos odd of monodromy Functional
-- statement:
--   **Final odd-map theorem through a positive orientation and a monodromy
--   functional.** This is `oddMap_degree_odd_of_monodromyFunctional` with the free
--   `SphereTopHomologyIso n` replaced by a bundled positive orientation; the action
--   hypothesis `fbar^*(α) = α` and its top-power consequence are discharged via the
--   constructed class `rpAlpha n m`. The remaining inputs are the orientation `o`,
--   the monodromy functional `m`, and the sphere-side comparison data.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L145-L154
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DegreePositiveIntegration.lean#L145-L154

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.oddMap_degreePos_odd_of_monodromyFunctional (o : SphereOrientationPos)
    {n : ℕ} (hn : 1 ≤ n) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (hne : projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0)
    (hcmp : spherePullback f n (projPullback n n (cupPowZMod2 (rpAlpha n m) n))
              = projPullback n n (cupPowZMod2 (rpAlpha n m) n) →
            projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0 →
            (degreePos o hn f : ZMod 2) = 1) :
    Odd (degreePos o hn f) := by sorry
