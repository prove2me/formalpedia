-- Prove2me | Theorems.hex_a6.hex_31.Thm_Nikodym_LowerBound_finiteRingKrullDim
-- name    : Nikodym.LowerBound.finiteRingKrullDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:33.823546+00:00
-- url     : https://prove2.me/theorems/a631fb4f-2215-4da7-9e50-d82acb947067
-- title:
--   Lower Bound: finite Ring Krull Dim
-- statement:
--   Blueprint A01 (2): a finitely generated domain over a field has finite Krull dimension.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L171-L174
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L171-L174

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K

theorem Nikodym.LowerBound.finiteRingKrullDim : FiniteRingKrullDim A := by sorry
