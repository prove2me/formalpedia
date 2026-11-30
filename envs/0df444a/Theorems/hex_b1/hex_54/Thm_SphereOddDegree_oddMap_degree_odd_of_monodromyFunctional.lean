-- Prove2me | Theorems.hex_b1.hex_54.Thm_SphereOddDegree_oddMap_degree_odd_of_monodromyFunctional
-- name    : SphereOddDegree.oddMap_degree_odd_of_monodromyFunctional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:20:42.042131+00:00
-- url     : https://prove2.me/theorems/b15453f2-cb9a-44a9-94a0-a8d4264957bf
-- title:
--   Sphere Odd Degree: odd Map degree odd of monodromy Functional
-- statement:
--   **Top-class assembly with both `fbar^*(α) = α` and the power step discharged.**
--   Taking the top class to be the `n`-th cup power `(rpAlpha n m)ⁿ`, both the action
--   hypothesis `fbar^*(α) = α` (via `inducedOnRPPullback_rpAlpha`) and its power
--   consequence `fbar^*(αⁿ) = αⁿ` (via `inducedOnRP_cohPullback_cupPow_fixed`) are
--   proved. The only remaining inputs are the genuine sphere/degree-side ones
--   (`e`, `hne`, `hcmp`) and the single monodromy functional `m`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L380-L394
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L380-L394

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_of_monodromyFunctional {n : ℕ}
    (e : SphereTopHomologyIso n) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (hne : projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0)
    (hcmp : spherePullback f n (projPullback n n (cupPowZMod2 (rpAlpha n m) n))
              = projPullback n n (cupPowZMod2 (rpAlpha n m) n) →
            projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0 →
            (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) := by sorry
