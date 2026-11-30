-- Prove2me | Theorems.hex_79.hex_0e.Thm_SphereOddDegree_Even_intCast_zmodTwo
-- name    : SphereOddDegree.Even.intCast_zmodTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:54.451132+00:00
-- url     : https://prove2.me/theorems/790e57bb-e700-50c9-9b92-eff1aa93c0b6
-- title:
--   Even: int Cast zmod Two
-- statement:
--   An even integer reduces to `0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L47-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L47-L48

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.Even.intCast_zmodTwo {z : ℤ} (h : Even z) : (z : ZMod 2) = 0 := by sorry
