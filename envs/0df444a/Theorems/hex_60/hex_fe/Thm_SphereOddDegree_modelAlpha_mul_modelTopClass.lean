-- Prove2me | Theorems.hex_60.hex_fe.Thm_SphereOddDegree_modelAlpha_mul_modelTopClass
-- name    : SphereOddDegree.modelAlpha_mul_modelTopClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:27:50.676017+00:00
-- url     : https://prove2.me/theorems/60fed9a5-e281-5680-92e7-e76899c9ab43
-- title:
--   Sphere Odd Degree: model Alpha mul model Top Class
-- statement:
--   The generator annihilates the top class: `α · αⁿ = αⁿ⁺¹ = 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L67-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L67-L69

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.modelAlpha_mul_modelTopClass (n : ℕ) :
    modelAlpha n * modelTopClass n = 0 := by sorry
