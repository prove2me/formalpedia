-- Prove2me | Theorems.hex_d5.hex_50.Thm_Nikodym_LowerBound_exists_ringKrullDim_eq_natCast
-- name    : Nikodym.LowerBound.exists_ringKrullDim_eq_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:02:38.322148+00:00
-- url     : https://prove2.me/theorems/d550802b-0ba1-466a-903c-258ee15265a6
-- title:
--   Lower Bound: exists ring Krull Dim eq nat Cast
-- statement:
--   Blueprint A01 (2): the Krull dimension of a finitely generated domain over a field is a natural
--   number.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L165-L167
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L165-L167

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K

theorem Nikodym.LowerBound.exists_ringKrullDim_eq_natCast : ∃ n : ℕ, ringKrullDim A = n := by sorry
