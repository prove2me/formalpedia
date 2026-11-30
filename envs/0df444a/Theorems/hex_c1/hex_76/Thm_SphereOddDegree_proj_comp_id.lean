-- Prove2me | Theorems.hex_c1.hex_76.Thm_SphereOddDegree_proj_comp_id
-- name    : SphereOddDegree.proj_comp_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:04.954178+00:00
-- url     : https://prove2.me/theorems/c176eb91-ee39-5830-98fb-a78f60ea50e9
-- title:
--   Sphere Odd Degree: proj comp id
-- statement:
--   The identity map is (trivially) a deck transformation of `proj n`:
--   `proj n ∘ id = proj n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L128-L130
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L128-L130

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_comp_id (n : ℕ) :
    (proj n).comp (ContinuousMap.id (Sphere n)) = proj n := by sorry
