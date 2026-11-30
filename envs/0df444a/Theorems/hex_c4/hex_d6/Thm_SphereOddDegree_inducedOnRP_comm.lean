-- Prove2me | Theorems.hex_c4.hex_d6.Thm_SphereOddDegree_inducedOnRP_comm
-- name    : SphereOddDegree.inducedOnRP_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:42.912708+00:00
-- url     : https://prove2.me/theorems/c4d691b0-df3c-4e73-918e-452704d83f5d
-- title:
--   Sphere Odd Degree: induced On RP comm
-- statement:
--   Commutativity of the square defining the descended map, pointwise.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L229-L236
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L229-L236

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_comm
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f) :
  ∀ x : Sphere n,
    inducedOnRP f hf (proj n x) = proj n (f x) := by sorry
