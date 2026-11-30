-- Prove2me | Theorems.hex_8d.hex_fc.Thm_Nikodym_LowerBound_height_eq_of_isMaximal_of_ringKrullDim_eq
-- name    : Nikodym.LowerBound.height_eq_of_isMaximal_of_ringKrullDim_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:46.145793+00:00
-- url     : https://prove2.me/theorems/8dfc2e9f-ab29-5ca7-8008-120b5cc9cdec
-- title:
--   Lower Bound: height eq of is Maximal of ring Krull Dim eq
-- statement:
--   Blueprint A01 (4): `ℕ∞`-valued form of `height_eq_ringKrullDim_of_isMaximal`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L264-L268
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L264-L268

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K

theorem Nikodym.LowerBound.height_eq_of_isMaximal_of_ringKrullDim_eq {n : ℕ} (hn : ringKrullDim A = n)
    (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) : 𝔪.height = n := by sorry
