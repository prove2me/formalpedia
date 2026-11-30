-- Prove2me | Theorems.hex_77.hex_e6.Thm_SphereOddDegree_degreeOfIso_antipodal_emod_two
-- name    : SphereOddDegree.degreeOfIso_antipodal_emod_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:33:18.02155+00:00
-- url     : https://prove2.me/theorems/77e61142-2f5b-5788-aa64-6ccb74aad825
-- title:
--   Sphere Odd Degree: degree Of Iso antipodal emod two
-- statement:
--   **The degree of the antipodal map is `≡ 1 (mod 2)`** (relative to any chosen
--   `e`). This is the parity statement `degree(antipodal) ≡ 1 mod 2` expressed as an integer remainder statement.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L66-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L66-L68

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_antipodal_emod_two {n : ℕ} (e : SphereTopHomologyIso n) :
    degreeOfIso e (antipodal n) % 2 = 1 := by sorry
