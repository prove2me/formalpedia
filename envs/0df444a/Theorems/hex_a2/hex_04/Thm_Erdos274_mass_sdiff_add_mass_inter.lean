-- Prove2me | Theorems.hex_a2.hex_04.Thm_Erdos274_mass_sdiff_add_mass_inter
-- name    : Erdos274.mass_sdiff_add_mass_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:42.319638+00:00
-- url     : https://prove2.me/theorems/a20447cc-41c4-5150-b5e0-4f73f8e404f6
-- title:
--   Erdos274: mass sdiff add mass inter
-- statement:
--   Splitting a set into a difference and an intersection splits its mass.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L87-L91
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L87-L91

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.mass_sdiff_add_mass_inter (S T : Finset ℕ) :
    mass (S \ T) + mass (S ∩ T) = mass S := by sorry
