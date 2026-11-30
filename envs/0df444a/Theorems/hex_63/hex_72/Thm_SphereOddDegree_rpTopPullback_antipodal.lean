-- Prove2me | Theorems.hex_63.hex_72.Thm_SphereOddDegree_rpTopPullback_antipodal
-- name    : SphereOddDegree.rpTopPullback_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:43:59.288528+00:00
-- url     : https://prove2.me/theorems/6372acc6-20a3-59e4-a040-efc1e9491325
-- title:
--   Sphere Odd Degree: rp Top Pullback antipodal
-- statement:
--   The descended antipodal map acts as the identity on the top cohomology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L45-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RPnTopClassAlphaPower.lean#L45-L47

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.rpTopPullback_antipodal (n : ℕ) :
    rpTopPullback (antipodal n) (isOddMap_antipodal n) = 𝟙 (rpTopCohomology n) := by sorry
