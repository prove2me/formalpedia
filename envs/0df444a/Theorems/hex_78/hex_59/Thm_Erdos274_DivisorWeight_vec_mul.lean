-- Prove2me | Theorems.hex_78.hex_59.Thm_Erdos274_DivisorWeight_vec_mul
-- name    : Erdos274.DivisorWeight.vec_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:48.725574+00:00
-- url     : https://prove2.me/theorems/7859208e-7fa4-54aa-be65-77d1dc8bf135
-- title:
--   Divisor Weight: vec mul
-- statement:
--   The Divisor Weight construction uses the vec mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L80-L82
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L80-L82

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

theorem Erdos274.DivisorWeight.vec_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : vec q (a * b) = vec q a + vec q b := by sorry
