-- Prove2me | Theorems.hex_51.hex_ff.Thm_SphereOddDegree_RP_exists_rep
-- name    : SphereOddDegree.RP.exists_rep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:13.74877+00:00
-- url     : https://prove2.me/theorems/51ff5aa2-aca4-5c41-9a3e-e76c4d8168eb
-- title:
--   RP: exists rep
-- statement:
--   Every point of `RP n` is the image under `proj n` of some sphere point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L156-L157
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L156-L157

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.RP.exists_rep {n : ℕ} (q : RP n) : ∃ x : Sphere n, proj n x = q := by sorry
