-- Prove2me | Theorems.hex_a4.hex_df.Thm_SphereOddDegree_odd_neg_one_pow_succ
-- name    : SphereOddDegree.odd_neg_one_pow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:33:08.181147+00:00
-- url     : https://prove2.me/theorems/a4df1064-88eb-5809-9024-64a5be8b502c
-- title:
--   Sphere Odd Degree: odd neg one pow succ
-- statement:
--   `(-1)^(n+1)` is odd (it is `±1`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L28-L29
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L28-L29

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.odd_neg_one_pow_succ (n : ℕ) : Odd ((-1 : ℤ) ^ (n + 1)) := by sorry
