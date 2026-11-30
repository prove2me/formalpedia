-- Prove2me | Theorems.hex_9f.hex_ea.Thm_SphereOddDegree_RPnCohomologyToModelHom_map_cupPow
-- name    : SphereOddDegree.RPnCohomologyToModelHom.map_cupPow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:51:13.751815+00:00
-- url     : https://prove2.me/theorems/9fea52a2-2cb3-5e7f-8ad6-a171676279c6
-- title:
--   RPn Cohomology To Model Hom: map cup Pow
-- statement:
--   The bridge sends the `k`-th cup power of the chosen class `α` to `modelAlpha n ^ k`.
--   This is the computation that transports the model nonvanishing facts to the actual
--   cohomology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L58-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnCohomologyRingBridge.lean#L58-L64

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.RPnCohomologyToModelHom
variable {n : ℕ}

theorem SphereOddDegree.RPnCohomologyToModelHom.map_cupPow (Φ : RPnCohomologyToModelHom n) (k : ℕ) :
    Φ.toFun k (cupPowZMod2 Φ.alpha k) = modelAlpha n ^ k := by sorry
