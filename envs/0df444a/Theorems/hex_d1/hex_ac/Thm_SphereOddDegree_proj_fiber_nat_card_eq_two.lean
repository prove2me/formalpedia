-- Prove2me | Theorems.hex_d1.hex_ac.Thm_SphereOddDegree_proj_fiber_nat_card_eq_two
-- name    : SphereOddDegree.proj_fiber_nat_card_eq_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:18.128676+00:00
-- url     : https://prove2.me/theorems/d1ac724e-3c32-563a-9ac4-499ea34f0efb
-- title:
--   Sphere Odd Degree: proj fiber nat card eq two
-- statement:
--   Every fiber of `proj n` has exactly two elements (`Nat.card` version).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L460-L463
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/RealProjectiveSpace.lean#L460-L463

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.proj_fiber_nat_card_eq_two {n : ℕ} (q : RP n) :
    Nat.card (proj n ⁻¹' {q}) = 2 := by sorry
