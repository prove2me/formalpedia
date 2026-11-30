-- Prove2me | Theorems.hex_4f.hex_58.Thm_SphereOddDegree_oddMap_degree_odd_of_ringBridge
-- name    : SphereOddDegree.oddMap_degree_odd_of_ringBridge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:22:31.313961+00:00
-- url     : https://prove2.me/theorems/4f58bca6-1526-5771-adcf-555190d127d7
-- title:
--   Sphere Odd Degree: odd Map degree odd of ring Bridge
-- statement:
--   **Conditional final odd-map degree theorem from the single ring-bridge
--   hypothesis.** This is the same conclusion as
--   `oddMap_degree_odd_of_cohomological_inputs`, but with the four separate RPⁿ-side
--   inputs (`alpha`, `alphaPow`, `hpow`, and the RPⁿ-level nonvanishing `αⁿ ≠ 0`)
--   replaced by the **single** model-side ring-bridge hypothesis
--   `Φ : RPnCohomologyToModelHom n` (`RPnCohomologyRingBridge.lean`).
--
--   Given the bridge `Φ`:
--
--   * the degree-one class is `α := Φ.alpha ∈ H¹(RPⁿ; F₂)`;
--   * the top class is its `n`-th cup power `αⁿ := cupPowZMod2 Φ.alpha n ∈ Hⁿ(RPⁿ; F₂)`;
--   * the step `fbar^*(α) = α ⇒ fbar^*(αⁿ) = αⁿ` is discharged automatically by the
--    proved cohomology-level cup-power naturality
--    (`rpAlpha_power_top_fixed_ne_zero`), and `αⁿ ≠ 0` is supplied by the bridge as
--    well, so neither needs to be assumed separately.
--
--   The only remaining inputs are the genuinely sphere and degree side ones: the action
--   hypothesis `hα_fixed` (`fbar^*(α) = α`, gated on the degree-one UCT identifying
--   `α`), the sphere nonvanishing `hne`, and the top-class/degree comparison `hcmp`.
--   Thus the RPⁿ top-class story is reduced to the one explicit input `Φ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L148-L159
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L148-L159

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_of_ringBridge {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (Φ : RPnCohomologyToModelHom n)
    (hα_fixed : (inducedOnRPPullback f hf 1).hom Φ.alpha = Φ.alpha)
    (hne : projPullback n n (cupPowZMod2 Φ.alpha n) ≠ 0)
    (hcmp : spherePullback f n (projPullback n n (cupPowZMod2 Φ.alpha n))
              = projPullback n n (cupPowZMod2 Φ.alpha n) →
            projPullback n n (cupPowZMod2 Φ.alpha n) ≠ 0 →
            (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) := by sorry
