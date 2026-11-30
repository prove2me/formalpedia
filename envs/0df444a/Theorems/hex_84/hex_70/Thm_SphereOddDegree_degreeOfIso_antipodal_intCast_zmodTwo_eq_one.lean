-- Prove2me | Theorems.hex_84.hex_70.Thm_SphereOddDegree_degreeOfIso_antipodal_intCast_zmodTwo_eq_one
-- name    : SphereOddDegree.degreeOfIso_antipodal_intCast_zmodTwo_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:38:38.32694+00:00
-- url     : https://prove2.me/theorems/8470ca30-6cf6-53b9-9212-d36bccb1dc33
-- title:
--   Sphere Odd Degree: degree Of Iso antipodal int Cast zmod Two eq one
-- statement:
--   **The mod-2 degree of the antipodal map is `1`.** This is the `F₂` phrasing of
--   the proved parity fact `Odd (degree (antipodal n))`, and the parity content of
--   the classical value `degree (antipodal n) = (-1)^(n+1)` (which is `≡ 1 mod 2`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L156-L159
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L156-L159

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_antipodal_intCast_zmodTwo_eq_one {n : ℕ}
    (e : SphereTopHomologyIso n) :
    ((degreeOfIso e (antipodal n) : ZMod 2)) = 1 := by sorry
