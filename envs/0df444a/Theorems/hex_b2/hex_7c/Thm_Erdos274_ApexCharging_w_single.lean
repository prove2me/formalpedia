-- Prove2me | Theorems.hex_b2.hex_7c.Thm_Erdos274_ApexCharging_w_single
-- name    : Erdos274.ApexCharging.w_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:37:21.516868+00:00
-- url     : https://prove2.me/theorems/b27c5553-9719-4a8d-b094-76477d712765
-- title:
--   Apex Charging: w single
-- statement:
--   The Apex Charging construction uses the w single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L306-L309
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ApexCharging.lean#L306-L309

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
variable [Fintype ι]

theorem Erdos274.ApexCharging.w_single (r : ι → ℝ≥0∞) (i : ι) (m : ℕ) : w r (Pi.single i m) = r i ^ m := by sorry
