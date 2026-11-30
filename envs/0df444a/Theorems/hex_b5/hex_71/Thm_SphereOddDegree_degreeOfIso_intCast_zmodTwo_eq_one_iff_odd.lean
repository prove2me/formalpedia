-- Prove2me | Theorems.hex_b5.hex_71.Thm_SphereOddDegree_degreeOfIso_intCast_zmodTwo_eq_one_iff_odd
-- name    : SphereOddDegree.degreeOfIso_intCast_zmodTwo_eq_one_iff_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:50:49.128056+00:00
-- url     : https://prove2.me/theorems/b571dfbb-17cd-41ad-a4dc-fe787b5018f4
-- title:
--   Sphere Odd Degree: degree Of Iso int Cast zmod Two eq one iff odd
-- statement:
--   **The mod-2 degree comparison theorem.** The reduction of the integer degree
--   to `ZMod 2` equals `1` iff the integer degree is odd. This is the precise sense
--   in which "`(degree f : ZMod 2) = 1`" and "`Odd (degree f)`" are interchangeable —
--   the two phrasings of the final odd-degree theorem.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L131-L134
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L131-L134

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.degreeOfIso_intCast_zmodTwo_eq_one_iff_odd {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) :
    ((degreeOfIso e f : ZMod 2) = 1) ↔ Odd (degreeOfIso e f) := by sorry
