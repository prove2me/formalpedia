-- Prove2me | Theorems.hex_b2.hex_f6.Thm_SphereOddDegree_rpAlpha_power_ne_zero
-- name    : SphereOddDegree.rpAlpha_power_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:55:05.934875+00:00
-- url     : https://prove2.me/theorems/b2f611a9-b637-5d7e-9ee9-caa70868b4c5
-- title:
--   Sphere Odd Degree: rp Alpha power ne zero
-- statement:
--   **Conditional sub-truncation nonvanishing, in the actual cohomology.** Given the
--   bridge `Φ`, the `k`-th cup power of `α` is nonzero in the genuine `Hᵏ(RPⁿ; F₂)` for
--   every `k ≤ n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L71-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L71-L75

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.rpAlpha_power_ne_zero {n : ℕ} (Φ : RPnCohomologyToModelHom n) {k : ℕ}
    (hk : k ≤ n) : cupPowZMod2 Φ.alpha k ≠ 0 := by sorry
