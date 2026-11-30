-- Prove2me | Theorems.hex_b8.hex_35.Thm_SphereOddDegree_rpAlpha_power_succ_eq_zero
-- name    : SphereOddDegree.rpAlpha_power_succ_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:32:45.959129+00:00
-- url     : https://prove2.me/theorems/b8356273-c9f2-5b06-bd9b-20e07d1dddd1
-- title:
--   Sphere Odd Degree: rp Alpha power succ eq zero
-- statement:
--   **Conditional truncation relation, in the actual cohomology.** Given the
--   injective bridge, `αⁿ⁺¹ = 0` in the genuine `Hⁿ⁺¹(RPⁿ; F₂)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L96-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L96-L99

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.rpAlpha_power_succ_eq_zero {n : ℕ} (e : RPnCohomologyRingModelEmbedding n) :
    cupPowZMod2 e.alpha (n + 1) = 0 := by sorry
