-- Prove2me | Theorems.hex_da.hex_c6.Thm_SphereOddDegree_oddMap_degree_mod_two_eq_one_of_top_class_comparison
-- name    : SphereOddDegree.oddMap_degree_mod_two_eq_one_of_top_class_comparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:15:20.273827+00:00
-- url     : https://prove2.me/theorems/dac60b62-714d-53f7-819d-cc9aa8e975f6
-- title:
--   Sphere Odd Degree: odd Map degree mod two eq one of top class comparison
-- statement:
--   **Conditional mod-2 degree comparison from the top class.**
--
--   Given a top class `a ∈ Hⁿ(RPⁿ; F₂)` that is fixed by the descended odd map
--   (`fbar^* a = a`) and whose double-cover image `proj^* a` is a nonzero element of
--   `Hⁿ(Sⁿ; F₂)`, the *only* remaining input is the **top-class / degree comparison**
--   `hcmp`: that `f^*` fixing the nonzero sphere top class forces
--   `degree f ≡ 1 (mod 2)`. Under that input the mod-2 degree is `1`.
--
--   The genuine work — pushing `fbar^* a = a` to `f^*(proj^* a) = proj^* a` via the
--   double-cover naturality square — is done by `spherePullback_fixes_projPullback`;
--   `hcmp` then consumes that fact.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L70-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L70-L78

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_mod_two_eq_one_of_top_class_comparison {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (a : rpCohomology n n)
    (hfix : inducedOnRPPullback f hf n a = a)
    (hne : projPullback n n a ≠ 0)
    (hcmp : spherePullback f n (projPullback n n a) = projPullback n n a →
            projPullback n n a ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    (degreeOfIso e f : ZMod 2) = 1 := by sorry
