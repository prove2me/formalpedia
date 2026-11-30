-- Prove2me | Theorems.hex_99.hex_78.Thm_SphereOddDegree_degreeOfIso_antipodal_intCast_zmodTwo_eq_neg_one_pow
-- name    : SphereOddDegree.degreeOfIso_antipodal_intCast_zmodTwo_eq_neg_one_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:11.626124+00:00
-- url     : https://prove2.me/theorems/99789d93-1165-47b6-8f55-cf47f6aafb28
-- title:
--   Sphere Odd Degree: degree Of Iso antipodal int Cast zmod Two eq neg one pow
-- statement:
--   **Mod-2 agreement with the target value, in `ZMod 2`.** The reduction of the
--   antipodal degree equals the reduction of `(-1)^(n+1)`; both are `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L163-L168
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L163-L168

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_antipodal_intCast_zmodTwo_eq_neg_one_pow {n : ℕ}
    (e : SphereTopHomologyIso n) :
    ((degreeOfIso e (antipodal n) : ZMod 2))
      = (((-1 : ℤ) ^ (n + 1) : ℤ) : ZMod 2) := by sorry
