-- Prove2me | Theorems.hex_84.hex_48.Thm_Nikodym_LowerBound_ringKrullDim_quotient_add_one_of_mem_minimalPrimes
-- name    : Nikodym.LowerBound.ringKrullDim_quotient_add_one_of_mem_minimalPrimes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:06:52.365689+00:00
-- url     : https://prove2.me/theorems/844882a3-67cd-5d2f-a0b0-e408fd5320ab
-- title:
--   Lower Bound: ring Krull Dim quotient add one of mem minimal Primes
-- statement:
--   Blueprint A01 (5): **a minimal prime over a nonzero element drops the dimension by exactly
--   one.**
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L273-L291
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L273-L291

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K

theorem Nikodym.LowerBound.ringKrullDim_quotient_add_one_of_mem_minimalPrimes {f : A} (hf : f ≠ 0) {P : Ideal A}
    (hP : P ∈ (Ideal.span {f}).minimalPrimes) :
    ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by sorry
