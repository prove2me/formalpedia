-- Prove2me | Theorems.hex_5c.hex_98.Thm_SphereOddDegree_proj_fiber_eq
-- name    : SphereOddDegree.proj_fiber_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:16.467793+00:00
-- url     : https://prove2.me/theorems/5c98c4ab-0be6-538f-8436-43cc65875222
-- title:
--   Sphere Odd Degree: proj fiber eq
-- statement:
--   The fiber of `proj n` over an arbitrary point `q : RP n` is the antipodal
--   pair `{x, -x}` of any representative `x` of `q`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L442-L445
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L442-L445

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_eq {n : ℕ} {q : RP n} {x : Sphere n} (hx : proj n x = q) :
    proj n ⁻¹' {q} = {x, -x} := by sorry
