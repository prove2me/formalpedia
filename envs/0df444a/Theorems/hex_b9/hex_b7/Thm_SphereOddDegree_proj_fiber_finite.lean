-- Prove2me | Theorems.hex_b9.hex_b7.Thm_SphereOddDegree_proj_fiber_finite
-- name    : SphereOddDegree.proj_fiber_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:35.535528+00:00
-- url     : https://prove2.me/theorems/b9b70287-7ffa-4262-88c0-e3d206980418
-- title:
--   Sphere Odd Degree: proj fiber finite
-- statement:
--   Every fiber of `proj n` is finite (it has exactly two elements).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L466-L468
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L466-L468

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_finite {n : ℕ} (q : RP n) :
    (proj n ⁻¹' {q}).Finite := by sorry
