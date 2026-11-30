-- Prove2me | Theorems.hex_85.hex_c5.Thm_SphereOddDegree_rpAlpha_power_eq_zero_iff
-- name    : SphereOddDegree.rpAlpha_power_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:33:19.890287+00:00
-- url     : https://prove2.me/theorems/85c50482-686b-580e-9cfc-b40518cb3a2d
-- title:
--   Sphere Odd Degree: rp Alpha power eq zero iff
-- statement:
--   **Conditional full power-vanishing characterization, in the actual cohomology.**
--   Given the injective bridge, the cup power `αᵏ` vanishes in `Hᵏ(RPⁿ; F₂)` exactly at
--   and beyond the truncation bound: `αᵏ = 0 ↔ n+1 ≤ k`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L104-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L104-L113

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.rpAlpha_power_eq_zero_iff {n : ℕ} (e : RPnCohomologyRingModelEmbedding n) (k : ℕ) :
    cupPowZMod2 e.alpha k = 0 ↔ n + 1 ≤ k := by sorry
