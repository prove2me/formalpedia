-- Prove2me | Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
-- name    : Erdos274.divisorMass_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:48:56.744822+00:00
-- url     : https://prove2.me/theorems/aff9e3ad-2b87-4739-ad3c-dc832fd3f3a0
-- title:
--   Erdos274: divisor Mass singleton
-- statement:
--   Gauss's totient identity says that a singleton size has mass equal to
--   that size.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L54-L55
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L54-L55

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisorMass_singleton (m : ℕ) : divisorMass {m} = m := by sorry
