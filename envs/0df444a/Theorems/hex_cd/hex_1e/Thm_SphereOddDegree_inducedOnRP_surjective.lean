-- Prove2me | Theorems.hex_cd.hex_1e.Thm_SphereOddDegree_inducedOnRP_surjective
-- name    : SphereOddDegree.inducedOnRP_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:36.13176+00:00
-- url     : https://prove2.me/theorems/cd1eb8c7-8ba2-5e82-a1c9-aa2e3e0909b3
-- title:
--   Sphere Odd Degree: induced On RP surjective
-- statement:
--   The descended map is surjective whenever the odd map it descends from is
--   surjective. (Surjectivity of `proj n` lets us lift any target point, and the
--   commuting square `inducedOnRP_comm` transports a preimage upstairs to a preimage
--   downstairs.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L339-L348
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L339-L348

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_surjective
    {n : ℕ}
    {f : C(Sphere n, Sphere n)}
    (hf : IsOddMap f)
    (hsurj : Function.Surjective f) :
    Function.Surjective (inducedOnRP f hf) := by sorry
