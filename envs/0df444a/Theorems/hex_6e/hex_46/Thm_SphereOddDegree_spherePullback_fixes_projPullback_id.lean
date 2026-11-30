-- Prove2me | Theorems.hex_6e.hex_46.Thm_SphereOddDegree_spherePullback_fixes_projPullback_id
-- name    : SphereOddDegree.spherePullback_fixes_projPullback_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:29:10.647777+00:00
-- url     : https://prove2.me/theorems/6e4696e0-ddbe-525a-ba08-c757df5223c2
-- title:
--   Sphere Odd Degree: sphere Pullback fixes proj Pullback id
-- statement:
--   Sanity check: for the identity map every top class is fixed, so the
--   naturality core fires trivially — `f^*` fixes `proj^*` of any top class.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L400-L404
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L400-L404

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.spherePullback_fixes_projPullback_id {n : ℕ} (a : rpCohomology n n) :
    spherePullback (ContinuousMap.id (Sphere n)) n (projPullback n n a)
      = projPullback n n a := by sorry
