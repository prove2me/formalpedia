-- Prove2me | Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
-- name    : SphereOddDegree.proj_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:33:12.985055+00:00
-- url     : https://prove2.me/theorems/9c9d4e55-a3bd-4077-b034-9014835de73e
-- title:
--   Sphere Odd Degree: proj antipodal
-- statement:
--   The antipodal map commutes with the projection: `proj n (antipodal n x) =
--   proj n x`. This is `proj_neg` phrased through the bundled antipodal map, and is
--   the pointwise statement that the antipodal map is a deck transformation of the
--   double cover `proj n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L114-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L114-L116

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_antipodal {n : ℕ} (x : Sphere n) :
    proj n (antipodal n x) = proj n x := by sorry
