-- Prove2me | Theorems.hex_ac.hex_ad.Thm_Erdos274_divisorClosure_union
-- name    : Erdos274.divisorClosure_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:39.136586+00:00
-- url     : https://prove2.me/theorems/acad3eaa-30f1-442f-867b-597e02ea13db
-- title:
--   Erdos274: divisor Closure union
-- statement:
--   Divisor closure turns a union of size sets into a union.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L111-L114
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L111-L114

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisorClosure_union (R T : Finset ℕ) :
    divisorClosure (R ∪ T) = divisorClosure R ∪ divisorClosure T := by sorry
