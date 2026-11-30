-- Prove2me | Theorems.hex_7e.hex_3f.Thm_SphereOddDegree_inducedOnRP_injOn_fiber
-- name    : SphereOddDegree.inducedOnRP_injOn_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:48:48.437144+00:00
-- url     : https://prove2.me/theorems/7e3fe766-b7ab-5cb5-bb51-2fcbb59da9e5
-- title:
--   Sphere Odd Degree: induced On RP inj On fiber
-- statement:
--   The odd map `f` is injective on each (two-element) fiber of `proj n`: it
--   cannot identify the two antipodal points `x` and `-x`, since `f (-x) = -f x ≠
--   f x`. This is the injective-on-fibers half of the statement that `f` restricts
--   to a bijection between the two-element fibers.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L531-L541
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L531-L541

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRP_injOn_fiber {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (x : Sphere n) :
    Set.InjOn f (proj n ⁻¹' {proj n x}) := by sorry
