-- Prove2me | Theorems.hex_52.hex_1a.Thm_Nikodym_LowerBound_ringKrullDim_eq_of_isIntegral
-- name    : Nikodym.LowerBound.ringKrullDim_eq_of_isIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:01:26.856107+00:00
-- url     : https://prove2.me/theorems/521abad7-5239-421f-9d69-56dfd1ddac9e
-- title:
--   Lower Bound: ring Krull Dim eq of is Integral
-- statement:
--   Blueprint A01 (1): **integral extensions preserve Krull dimension.**
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L94-L96
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L94-L96

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem Nikodym.LowerBound.ringKrullDim_eq_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by sorry
