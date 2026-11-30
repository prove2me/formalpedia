-- Prove2me | Theorems.hex_a9.hex_2b.Thm_SphereOddDegree_spherePullback_fixes_projPullback_antipodal
-- name    : SphereOddDegree.spherePullback_fixes_projPullback_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:29:17.511141+00:00
-- url     : https://prove2.me/theorems/a92ba4a3-cdf3-53c3-888d-80f073e45a07
-- title:
--   Sphere Odd Degree: sphere Pullback fixes proj Pullback antipodal
-- statement:
--   Sanity check: for the antipodal map (which descends to the identity on
--   `RPⁿ`) every top class is fixed, so `(antipodal)^*` fixes `proj^*` of any top
--   class.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L409-L412
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/FinalOddMapComparison.lean#L409-L412

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.spherePullback_fixes_projPullback_antipodal {n : ℕ} (a : rpCohomology n n) :
    spherePullback (antipodal n) n (projPullback n n a) = projPullback n n a := by sorry
