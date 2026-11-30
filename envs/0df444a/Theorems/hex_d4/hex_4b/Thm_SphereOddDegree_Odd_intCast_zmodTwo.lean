-- Prove2me | Theorems.hex_d4.hex_4b.Thm_SphereOddDegree_Odd_intCast_zmodTwo
-- name    : SphereOddDegree.Odd.intCast_zmodTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:38:35.575429+00:00
-- url     : https://prove2.me/theorems/d44b22be-5867-4b6f-8d10-4c46ada15813
-- title:
--   Odd: int Cast zmod Two
-- statement:
--   Forward direction of the parity bridge: an odd integer reduces to `1`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L39-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L39-L40

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.Odd.intCast_zmodTwo {z : ℤ} (h : Odd z) : (z : ZMod 2) = 1 := by sorry
