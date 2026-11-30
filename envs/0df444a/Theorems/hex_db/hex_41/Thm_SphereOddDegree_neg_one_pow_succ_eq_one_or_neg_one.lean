-- Prove2me | Theorems.hex_db.hex_41.Thm_SphereOddDegree_neg_one_pow_succ_eq_one_or_neg_one
-- name    : SphereOddDegree.neg_one_pow_succ_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:40.818677+00:00
-- url     : https://prove2.me/theorems/db415835-35c6-42b6-b36d-a7dd56b788a9
-- title:
--   Sphere Odd Degree: neg one pow succ eq one or neg one
-- statement:
--   `(-1)^(n+1)` is `1` or `-1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L36-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L36-L40

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.neg_one_pow_succ_eq_one_or_neg_one (n : ℕ) :
    ((-1 : ℤ) ^ (n + 1)) = 1 ∨ ((-1 : ℤ) ^ (n + 1)) = -1 := by sorry
