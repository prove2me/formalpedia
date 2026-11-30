-- Prove2me | Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal
-- name    : SphereOddDegree.isOddMap_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:05.271922+00:00
-- url     : https://prove2.me/theorems/55812cb7-e865-415f-9ac9-46ae13797bcc
-- title:
--   Sphere Odd Degree: is Odd Map antipodal
-- statement:
--   The antipodal map itself is odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L108-L111
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Antipodal.lean#L108-L111

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.isOddMap_antipodal (n : ℕ) :
    IsOddMap (antipodal n) := by sorry
