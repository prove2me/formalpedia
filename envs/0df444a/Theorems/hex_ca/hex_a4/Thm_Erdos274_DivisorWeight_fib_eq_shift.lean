-- Prove2me | Theorems.hex_ca.hex_a4.Thm_Erdos274_DivisorWeight_fib_eq_shift
-- name    : Erdos274.DivisorWeight.fib_eq_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:08.61785+00:00
-- url     : https://prove2.me/theorems/caa4cfb5-e7f7-5272-8272-f565d946165c
-- title:
--   Divisor Weight: fib eq shift
-- statement:
--   The Divisor Weight construction uses the fib eq shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L123-L146
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L123-L146

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}

theorem Erdos274.DivisorWeight.fib_eq_shift {v b : ι → ℕ} (hb : b ≤ v) :
    fib v b = shift b (univ.pi fun i ↦ if b i < v i then {0} else univ) := by sorry
