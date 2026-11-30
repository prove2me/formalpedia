-- Prove2me | Theorems.hex_cf.hex_55.Thm_Erdos274_Step4Criterion_step4Crit_of_bounds
-- name    : Erdos274.Step4Criterion.step4Crit_of_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:19.898904+00:00
-- url     : https://prove2.me/theorems/cf55bbcf-bf02-40c2-a6dd-afbcabb04630
-- title:
--   Step4 Criterion: step4 Crit of bounds
-- statement:
--   The Step4 Criterion construction uses the step4 Crit of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L53-L62
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L53-L62

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder

theorem Erdos274.Step4Criterion.step4Crit_of_bounds {p : ℕ} (hp : 2 ≤ p) {C S : ℚ} (hC : piBelow p ≤ C)
    (hS : sOrd p ≤ S) (h : C * (S + 1 / ((p : ℚ) - 1)) < 1) : step4Crit p := by sorry
