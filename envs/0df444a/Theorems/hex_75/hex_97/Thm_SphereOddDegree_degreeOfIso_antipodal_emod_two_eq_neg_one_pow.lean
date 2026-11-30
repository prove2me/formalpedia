-- Prove2me | Theorems.hex_75.hex_97.Thm_SphereOddDegree_degreeOfIso_antipodal_emod_two_eq_neg_one_pow
-- name    : SphereOddDegree.degreeOfIso_antipodal_emod_two_eq_neg_one_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:12.309359+00:00
-- url     : https://prove2.me/theorems/759786bf-b321-4b41-8084-be1cbafb51c7
-- title:
--   Sphere Odd Degree: degree Of Iso antipodal emod two eq neg one pow
-- statement:
--   **Mod-2 agreement with the target value.** The degree of the antipodal map
--   agrees with `(-1)^(n+1)` modulo `2`: both are odd. This is the parity content of
--   the full degree theorem, available now without the orientation sign.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L73-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L73-L76

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_antipodal_emod_two_eq_neg_one_pow {n : ℕ}
    (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) % 2 = ((-1 : ℤ) ^ (n + 1)) % 2 := by sorry
