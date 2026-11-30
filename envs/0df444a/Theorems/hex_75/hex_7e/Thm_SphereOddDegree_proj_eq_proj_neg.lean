-- Prove2me | Theorems.hex_75.hex_7e.Thm_SphereOddDegree_proj_eq_proj_neg
-- name    : SphereOddDegree.proj_eq_proj_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:22.873949+00:00
-- url     : https://prove2.me/theorems/757e0e8c-a29a-538a-bc3b-c56644fb2fd4
-- title:
--   Sphere Odd Degree: proj eq proj neg
-- statement:
--   A symmetric version of `proj_neg`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L94-L96
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L94-L96

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_eq_proj_neg {n : ℕ} (x : Sphere n) :
    proj n x = proj n (-x) := by sorry
