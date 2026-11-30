-- Prove2me | Theorems.hex_af.hex_5c.Thm_SphereOddDegree_proj_two_sheeted
-- name    : SphereOddDegree.proj_two_sheeted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:42.914774+00:00
-- url     : https://prove2.me/theorems/af5ce0ad-94e2-5c84-a3d6-79c7198b1054
-- title:
--   Sphere Odd Degree: proj two sheeted
-- statement:
--   Two-sheetedness of `proj n`, packaged: the fiber over `proj n x` is the
--   unordered pair `{x, -x}` of two distinct points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L419-L421
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L419-L421

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_two_sheeted {n : ℕ} (x : Sphere n) :
    x ≠ -x ∧ proj n ⁻¹' {proj n x} = {x, -x} := by sorry
