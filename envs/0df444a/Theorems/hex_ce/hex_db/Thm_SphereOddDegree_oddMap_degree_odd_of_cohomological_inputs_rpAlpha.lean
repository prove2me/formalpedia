-- Prove2me | Theorems.hex_ce.hex_db.Thm_SphereOddDegree_oddMap_degree_odd_of_cohomological_inputs_rpAlpha
-- name    : SphereOddDegree.oddMap_degree_odd_of_cohomological_inputs_rpAlpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:11.869783+00:00
-- url     : https://prove2.me/theorems/cedb97f4-cdd1-55b7-bdef-b7f45061a7e8
-- title:
--   Sphere Odd Degree: odd Map degree odd of cohomological inputs rp Alpha
-- statement:
--   **§3 assembly with `fbar^*(α) = α` discharged.** Same conclusion as
--   `oddMap_degree_odd_of_cohomological_inputs`, but with the action hypothesis
--   `hα_fixed` removed: it is supplied by `inducedOnRPPullback_rpAlpha` for the genuine
--   class `α := rpAlpha n m`. The only RPⁿ-side datum now needed is the monodromy
--   functional `m` (the degree-one Hurewicz input).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L361-L372
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L361-L372

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_of_cohomological_inputs_rpAlpha {n : ℕ}
    (e : SphereTopHomologyIso n) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (alphaPow : rpCohomology n n)
    (hpow : inducedOnRPPullback f hf 1 (rpAlpha n m) = rpAlpha n m →
            inducedOnRPPullback f hf n alphaPow = alphaPow)
    (hne : projPullback n n alphaPow ≠ 0)
    (hcmp : spherePullback f n (projPullback n n alphaPow) = projPullback n n alphaPow →
            projPullback n n alphaPow ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) := by sorry
