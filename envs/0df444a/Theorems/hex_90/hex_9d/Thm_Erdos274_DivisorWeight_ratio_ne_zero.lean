-- Prove2me | Theorems.hex_90.hex_9d.Thm_Erdos274_DivisorWeight_ratio_ne_zero
-- name    : Erdos274.DivisorWeight.ratio_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:07.613078+00:00
-- url     : https://prove2.me/theorems/909d18e1-b9f4-4f81-81eb-1b7e750231f4
-- title:
--   Divisor Weight: ratio ne zero
-- statement:
--   The Divisor Weight construction uses the ratio ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L89-L91
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L89-L91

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

theorem Erdos274.DivisorWeight.ratio_ne_zero (hq : ∀ i, (q i).Prime) (i : ι) : ratio q i ≠ 0 := by sorry
