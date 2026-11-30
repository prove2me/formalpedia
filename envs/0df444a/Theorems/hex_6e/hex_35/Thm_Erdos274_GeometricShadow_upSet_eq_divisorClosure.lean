-- Prove2me | Theorems.hex_6e.hex_35.Thm_Erdos274_GeometricShadow_upSet_eq_divisorClosure
-- name    : Erdos274.GeometricShadow.upSet_eq_divisorClosure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:40.473748+00:00
-- url     : https://prove2.me/theorems/6e358d07-5a7b-5fc8-9b98-0de5a0d0f86c
-- title:
--   Geometric Shadow: up Set eq divisor Closure
-- statement:
--   The event is the divisor closure of the shadow sizes — which is exactly
--   what `divisorMass` measures.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/GeometricShadow/UpSet.lean#L33-L44
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/GeometricShadow/UpSet.lean#L33-L44

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.NumberTheory.Divisors
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.GeometricShadow
open Finset

theorem Erdos274.GeometricShadow.upSet_eq_divisorClosure {r : ℕ} {S : Finset ℕ} (hr : r ≠ 0)
    (hS : ∀ s ∈ S, s ∣ r) : upSet r S = divisorClosure S := by sorry
