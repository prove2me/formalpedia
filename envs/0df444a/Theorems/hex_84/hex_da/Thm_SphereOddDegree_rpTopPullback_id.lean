-- Prove2me | Theorems.hex_84.hex_da.Thm_SphereOddDegree_rpTopPullback_id
-- name    : SphereOddDegree.rpTopPullback_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:43:28.910131+00:00
-- url     : https://prove2.me/theorems/84dae7ad-b2c8-5604-8b77-5aa77476db05
-- title:
--   Sphere Odd Degree: rp Top Pullback id
-- statement:
--   The Sphere Odd Degree construction uses the rp Top Pullback id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L40-L42
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L40-L42

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_04.hex_f8.Thm_SphereOddDegree_isOddMap_id

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.rpTopPullback_id (n : ℕ) :
    rpTopPullback (ContinuousMap.id (Sphere n)) (isOddMap_id n) = 𝟙 (rpTopCohomology n) := by sorry
