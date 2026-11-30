-- Prove2me | Theorems.hex_b0.hex_a9.Thm_SphereOddDegree_modTwoTopClassComparison_of_topHomologyScalar
-- name    : SphereOddDegree.modTwoTopClassComparison_of_topHomologyScalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:22:49.464862+00:00
-- url     : https://prove2.me/theorems/b0a9bdc7-bce4-57fd-8b59-489434e4cfb9
-- title:
--   Sphere Odd Degree: mod Two Top Class Comparison of top Homology Scalar
-- statement:
--   **The comparison follows from the top `F₂`-homology scalar action.** This is a
--   proved, formalized reduction: it derives `ModTwoTopClassComparison e` from
--   `ModTwoTopHomologyScalar e` using only the library's proved `F₂` universal
--   coefficient theorem (the Kronecker classifier's naturality and injectivity).
--
--   Given a self-map `f` fixing a nonzero top class `c ∈ Hⁿ(Sⁿ; F₂)`, the Kronecker
--   functional `ψ = ⟨c, ·⟩` is nonzero (injectivity) and `f_*`-invariant (naturality
--   plus `f^* c = c`); the scalar hypothesis turns invariance into `ψ z = d · ψ z`
--   for `d = degree f mod 2`, and since some `ψ z = 1` in `F₂` we get `d = 1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L218-L248
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L218-L248

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.modTwoTopClassComparison_of_topHomologyScalar {n : ℕ}
    (e : SphereTopHomologyIso n) (h : ModTwoTopHomologyScalar e) :
    ModTwoTopClassComparison e := by sorry
