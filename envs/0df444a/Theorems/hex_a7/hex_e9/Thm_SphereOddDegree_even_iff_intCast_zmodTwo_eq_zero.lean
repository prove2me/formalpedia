-- Prove2me | Theorems.hex_a7.hex_e9.Thm_SphereOddDegree_even_iff_intCast_zmodTwo_eq_zero
-- name    : SphereOddDegree.even_iff_intCast_zmodTwo_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:30.316124+00:00
-- url     : https://prove2.me/theorems/a7e97167-7ebf-4e77-a1af-28f4627094ab
-- title:
--   Sphere Odd Degree: even iff int Cast zmod Two eq zero
-- statement:
--   Reversed form of the even cast bridge: `z` is even iff its reduction in
--   `ZMod 2` is `0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L88-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L88-L89

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.even_iff_intCast_zmodTwo_eq_zero (z : ℤ) : Even z ↔ (z : ZMod 2) = 0 := by sorry
