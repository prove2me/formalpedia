-- Prove2me | Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
-- name    : Erdos274.DivisorWeight.Smooth.of_dvd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:01:06.889511+00:00
-- url     : https://prove2.me/theorems/bb3725e8-e2f3-4d5c-aa57-708984b12e9c
-- title:
--   Smooth: of dvd
-- statement:
--   The Smooth construction uses the of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L69-L70
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L69-L70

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

theorem Erdos274.DivisorWeight.Smooth.of_dvd {n d : ℕ} (hn : Smooth q n) (hd : d ∣ n) : Smooth q d := by sorry
