-- Prove2me | Theorems.hex_7c.hex_f3.Thm_Nikodym_LowerBound_sum_range_multichoose
-- name    : Nikodym.LowerBound.sum_range_multichoose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:40.298227+00:00
-- url     : https://prove2.me/theorems/7cf322a7-0599-51a2-bb3c-f0015b694afd
-- title:
--   Lower Bound: sum range multichoose
-- statement:
--   Blueprint F01: the elementary identity `∑_{k ≤ t} multichoose d k = multichoose (d+1) t`,
--   i.e. the number of monomials of degree at most `t` in `d` variables equals the number of monomials
--   of degree exactly `t` in `d + 1` variables.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L60-L64
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L60-L64

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.sum_range_multichoose (d t : ℕ) :
    ∑ k ∈ range (t + 1), d.multichoose k = (d + 1).multichoose t := by sorry
