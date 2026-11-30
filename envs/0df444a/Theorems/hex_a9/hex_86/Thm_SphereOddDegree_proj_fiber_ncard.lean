-- Prove2me | Theorems.hex_a9.hex_86.Thm_SphereOddDegree_proj_fiber_ncard
-- name    : SphereOddDegree.proj_fiber_ncard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:43:44.495509+00:00
-- url     : https://prove2.me/theorems/a986feb7-d43d-547e-8046-cdd4ad58262a
-- title:
--   Sphere Odd Degree: proj fiber ncard
-- statement:
--   The fiber of `proj n` over `proj n x` has exactly two elements (`Set.ncard`
--   version): the antipodal pair `{x, -x}` of two distinct points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L405-L408
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L405-L408

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_ncard {n : ℕ} (x : Sphere n) :
    (proj n ⁻¹' {proj n x}).ncard = 2 := by sorry
