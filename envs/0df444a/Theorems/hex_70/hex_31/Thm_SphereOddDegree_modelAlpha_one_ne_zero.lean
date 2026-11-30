-- Prove2me | Theorems.hex_70.hex_31.Thm_SphereOddDegree_modelAlpha_one_ne_zero
-- name    : SphereOddDegree.modelAlpha_one_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:29:47.154126+00:00
-- url     : https://prove2.me/theorems/7031bdef-c876-5416-92d6-cc71108ea6f2
-- title:
--   Sphere Odd Degree: model Alpha one ne zero
-- statement:
--   For `RP¹` the generator is nonzero: `α ≠ 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L139-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L139-L141

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.modelAlpha_one_ne_zero : modelAlpha 1 ≠ 0 := by sorry
