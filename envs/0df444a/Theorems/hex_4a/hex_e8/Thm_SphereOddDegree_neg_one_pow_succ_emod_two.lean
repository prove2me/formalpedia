-- Prove2me | Theorems.hex_4a.hex_e8.Thm_SphereOddDegree_neg_one_pow_succ_emod_two
-- name    : SphereOddDegree.neg_one_pow_succ_emod_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:51:43.798312+00:00
-- url     : https://prove2.me/theorems/4ae8cb1c-630b-55ff-b885-1c0aefbbbb1e
-- title:
--   Sphere Odd Degree: neg one pow succ emod two
-- statement:
--   `(-1)^(n+1) ≡ 1 (mod 2)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L32-L33
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L32-L33

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.neg_one_pow_succ_emod_two (n : ℕ) : ((-1 : ℤ) ^ (n + 1)) % 2 = 1 := by sorry
