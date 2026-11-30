-- Prove2me | Theorems.hex_61.hex_cf.Thm_SphereOddDegree_oddMap_degree_odd_final
-- name    : SphereOddDegree.oddMap_degree_odd_final
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:17:14.926922+00:00
-- url     : https://prove2.me/theorems/61cfc9e8-f210-5793-a7ba-20db1474903c
-- title:
--   Sphere Odd Degree: odd Map degree odd final
-- statement:
--   **The conditional near-final odd-map degree theorem.**
--
--   ```text
--   f odd ⇒ Odd (degree f),
--   ```
--
--   assembled from exactly the three remaining named topological blockers — and with
--   **no vacuous or redundant hypothesis** (in particular it does *not* route through
--   the degenerate `proj^*` avatar, for which `proj^*(αⁿ) = 0` when `n ≥ 1`):
--
--   * `e : SphereTopHomologyIso n` — the integral top-homology identification
--    `Hₙ(Sⁿ; ℤ) ≅ ℤ` that pins the integer degree `degreeOfIso e`; blocker branch
--    *sphere top homology* (`SphereTopHomologyReduction.lean`);
--   * `hcmp : ModTwoTopClassComparison e` — a self-map fixing a nonzero top
--    `F₂`-class has odd integer degree; blocker branch *mod-two degree comparison*
--    (the `F₂`-coefficient transfer/reduction, `ModTwoDegreeComparison.lean`);
--   * `htop : OddMapFixesTopClass n` — an odd self-map fixes a nonzero top
--    `F₂`-class; blocker branch *RPⁿ / double-cover descent* (the descended map acts
--    trivially on `Hⁿ(RPⁿ; F₂)`, transported by the transfer).
--
--   Every other ingredient is the library's *proved, unconditional* machinery: the
--   parity bridge `degreeOfIso_intCast_zmodTwo_eq_one_iff_odd`. The oddness
--   hypothesis `hf` is used genuinely (it feeds `htop` to produce the fixed nonzero
--   top class). Supplying genuine terms for `e`, `hcmp`, `htop` specializes this to
--   the unconditional final theorem with no change of proof.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L337-L343
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L337-L343

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.oddMap_degree_odd_final {n : ℕ}
    (e : SphereTopHomologyIso n) (hcmp : ModTwoTopClassComparison e)
    (htop : OddMapFixesTopClass n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) :
    Odd (degreeOfIso e f) := by sorry
