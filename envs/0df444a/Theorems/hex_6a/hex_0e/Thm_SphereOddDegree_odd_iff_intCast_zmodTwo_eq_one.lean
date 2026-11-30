-- Prove2me | Theorems.hex_6a.hex_0e.Thm_SphereOddDegree_odd_iff_intCast_zmodTwo_eq_one
-- name    : SphereOddDegree.odd_iff_intCast_zmodTwo_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:55.542982+00:00
-- url     : https://prove2.me/theorems/6a0ee483-458b-5d2f-9611-1f70fdfdae18
-- title:
--   Sphere Odd Degree: odd iff int Cast zmod Two eq one
-- statement:
--   Reversed form of the parity bridge: `z` is odd iff its reduction in `ZMod 2`
--   is `1`. Convenient when the hypothesis is phrased as `Odd z`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L83-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ModTwoDegreeComparison.lean#L83-L84

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree

theorem SphereOddDegree.odd_iff_intCast_zmodTwo_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by sorry
