-- Prove2me | Theorems.hex_70.hex_e9.Thm_SphereOddDegree_proj_fiber_encard_eq_two
-- name    : SphereOddDegree.proj_fiber_encard_eq_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:46:17.87221+00:00
-- url     : https://prove2.me/theorems/70e9a320-3985-544f-83ad-5de4b6524aae
-- title:
--   Sphere Odd Degree: proj fiber encard eq two
-- statement:
--   Every fiber of `proj n` has exactly two elements (`Set.encard` version).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L454-L457
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L454-L457

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_encard_eq_two {n : ℕ} (q : RP n) :
    (proj n ⁻¹' {q}).encard = 2 := by sorry
