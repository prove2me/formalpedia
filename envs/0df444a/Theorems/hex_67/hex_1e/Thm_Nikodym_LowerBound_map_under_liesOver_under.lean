-- Prove2me | Theorems.hex_67.hex_1e.Thm_Nikodym_LowerBound_map_under_liesOver_under
-- name    : Nikodym.LowerBound.map_under_liesOver_under
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:16.115009+00:00
-- url     : https://prove2.me/theorems/671e3a28-7439-5d7f-a6a5-ce52f6a63274
-- title:
--   Lower Bound: map under lies Over under
-- statement:
--   Blueprint A01 (4), auxiliary: the extension `(𝔪 ∩ R) S` of the contraction of an ideal `𝔪`
--   lies over `𝔪 ∩ R`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L100-L102
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L100-L102

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem Nikodym.LowerBound.map_under_liesOver_under (𝔪 : Ideal S) :
    ((𝔪.under R).map (algebraMap R S)).LiesOver (𝔪.under R) := by sorry
