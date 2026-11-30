-- Prove2me | Theorems.hex_4f.hex_64.Thm_SphereOddDegree_proj_isQuotientMap
-- name    : SphereOddDegree.proj_isQuotientMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:30.803196+00:00
-- url     : https://prove2.me/theorems/4f646af4-5d3a-42fb-b823-2e5598fe33aa
-- title:
--   Sphere Odd Degree: proj is Quotient Map
-- statement:
--   The projection is a quotient map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L84-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L84-L86

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_isQuotientMap (n : ℕ) :
    Topology.IsQuotientMap (proj n : Sphere n → RP n) := by sorry
