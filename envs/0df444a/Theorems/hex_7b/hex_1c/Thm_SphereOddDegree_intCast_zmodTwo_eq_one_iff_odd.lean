-- Prove2me | Theorems.hex_7b.hex_1c.Thm_SphereOddDegree_intCast_zmodTwo_eq_one_iff_odd
-- name    : SphereOddDegree.intCast_zmodTwo_eq_one_iff_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:56.83377+00:00
-- url     : https://prove2.me/theorems/7b1ce84c-5c56-5e58-b58e-86bd0682f8a9
-- title:
--   Sphere Odd Degree: int Cast zmod Two eq one iff odd
-- statement:
--   **The parity bridge.** For an integer `z`, its reduction in `ZMod 2` is `1`
--   iff `z` is odd. This is the entire comparison content of Route A: it converts the
--   `F₂` statement `(degree f : ZMod 2) = 1` into the integer statement
--   `Odd (degree f)` and back.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L29-L32
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L29-L32

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.intCast_zmodTwo_eq_one_iff_odd (z : ℤ) : (z : ZMod 2) = 1 ↔ Odd z := by sorry
