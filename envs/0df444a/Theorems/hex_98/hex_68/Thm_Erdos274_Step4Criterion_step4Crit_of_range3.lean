-- Prove2me | Theorems.hex_98.hex_68.Thm_Erdos274_Step4Criterion_step4Crit_of_range3
-- name    : Erdos274.Step4Criterion.step4Crit_of_range3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:52.247721+00:00
-- url     : https://prove2.me/theorems/986882e2-46ec-4cf0-a40a-dafd36a08541
-- title:
--   Step4 Criterion: step4 Crit of range3
-- statement:
--   **One certificate for a range**: `Π_b·(rangeBound3 a b + 1/(a−1)) < 1`
--   gives the criterion at every prime in `[a, b]`, for `5 ≤ a`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L109-L122
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L109-L122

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

theorem Erdos274.Step4Criterion.step4Crit_of_range3 {a b p : ℕ} (hp : p.Prime) (ha : 5 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (h : piBelow b * (rangeBound3 a b + 1 / ((a : ℚ) - 1)) < 1) : step4Crit p := by sorry
