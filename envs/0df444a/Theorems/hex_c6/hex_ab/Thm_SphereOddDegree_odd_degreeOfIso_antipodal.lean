-- Prove2me | Theorems.hex_c6.hex_ab.Thm_SphereOddDegree_odd_degreeOfIso_antipodal
-- name    : SphereOddDegree.odd_degreeOfIso_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:27:34.275858+00:00
-- url     : https://prove2.me/theorems/c6ab4509-461c-51d1-b897-5322db033d46
-- title:
--   Sphere Odd Degree: odd degree Of Iso antipodal
-- statement:
--   **The degree of the antipodal map is odd** (relative to any chosen
--   identification `e : Hₙ(Sⁿ;ℤ) ≅ ℤ`). This is the parity consequence of
--   `degree (antipodal n) = (-1)^(n+1)`, and it holds unconditionally on the sign:
--   the antipodal map is a self-homeomorphism, so its degree is `±1`, hence odd.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L60-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AntipodalDegree.lean#L60-L62

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.odd_degreeOfIso_antipodal {n : ℕ} (e : SphereTopHomologyIso n) :
    Odd (degreeOfIso e (antipodal n)) := by sorry
