-- Prove2me | Theorems.hex_c1.hex_7b.Thm_SphereOddDegree_degreeOfIso_homeomorph_intCast_zmodTwo_eq_one
-- name    : SphereOddDegree.degreeOfIso_homeomorph_intCast_zmodTwo_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:56:49.847054+00:00
-- url     : https://prove2.me/theorems/c17b9c81-8416-5b18-b74d-ee7a66d3e4a8
-- title:
--   Sphere Odd Degree: degree Of Iso homeomorph int Cast zmod Two eq one
-- statement:
--   **The mod-2 degree of a self-homeomorphism is `1`** (its integer degree is
--   `±1`, hence odd).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L147-L151
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L147-L151

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_homeomorph_intCast_zmodTwo_eq_one {n : ℕ}
    (e : SphereTopHomologyIso n) (h : Sphere n ≃ₜ Sphere n) :
    ((degreeOfIso e (h : C(Sphere n, Sphere n)) : ZMod 2)) = 1 := by sorry
