-- Prove2me | Theorems.hex_93.hex_af.Thm_Erdos274_DivisorWeight_Smooth_mul
-- name    : Erdos274.DivisorWeight.Smooth.mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:42.258211+00:00
-- url     : https://prove2.me/theorems/93af47a3-6c54-43ce-b3bf-5b4139776443
-- title:
--   Smooth: mul
-- statement:
--   Products of `q`-smooth positive integers remain `q`-smooth.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L73-L78
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L73-L78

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

theorem Erdos274.DivisorWeight.Smooth.mul {a b : ℕ} (ha : Smooth q a) (hb : Smooth q b) : Smooth q (a * b) := by sorry
