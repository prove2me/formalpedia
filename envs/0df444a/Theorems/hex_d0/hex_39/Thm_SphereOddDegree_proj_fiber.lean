-- Prove2me | Theorems.hex_d0.hex_39.Thm_SphereOddDegree_proj_fiber
-- name    : SphereOddDegree.proj_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:24.500333+00:00
-- url     : https://prove2.me/theorems/d0395d39-25ae-5cda-be1e-0a96d5c05c26
-- title:
--   Sphere Odd Degree: proj fiber
-- statement:
--   The fiber of `proj n` over `proj n x` is exactly the antipodal pair
--   `{x, -x}`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L390-L401
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L390-L401

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber {n : ℕ} (x : Sphere n) :
    proj n ⁻¹' {proj n x} = {x, -x} := by sorry
