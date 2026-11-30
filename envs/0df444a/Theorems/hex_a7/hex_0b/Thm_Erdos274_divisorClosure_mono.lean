-- Prove2me | Theorems.hex_a7.hex_0b.Thm_Erdos274_divisorClosure_mono
-- name    : Erdos274.divisorClosure_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:15.57747+00:00
-- url     : https://prove2.me/theorems/a70b3fbf-e56d-48c2-b6dd-19fcf4a749ae
-- title:
--   Erdos274: divisor Closure mono
-- statement:
--   Divisor closure is monotone.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L62-L66
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L62-L66

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisorClosure_mono {R T : Finset ℕ} (hRT : R ⊆ T) :
    divisorClosure R ⊆ divisorClosure T := by sorry
