-- Prove2me | Theorems.hex_a6.hex_d1.Thm_Erdos274_Step4Criterion_step4Crit_iff_ne_seven
-- name    : Erdos274.Step4Criterion.step4Crit_iff_ne_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:20.37187+00:00
-- url     : https://prove2.me/theorems/a6d1bbb7-48a8-4821-adbc-1a712c2111da
-- title:
--   Step4 Criterion: step4 Crit iff ne seven
-- statement:
--   **`7` is the only exception**: at a prime `p ≥ 5` the criterion holds exactly
--   when `p ≠ 7`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L469-L471
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L469-L471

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

theorem Erdos274.Step4Criterion.step4Crit_iff_ne_seven {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    step4Crit p ↔ p ≠ 7 := by sorry
