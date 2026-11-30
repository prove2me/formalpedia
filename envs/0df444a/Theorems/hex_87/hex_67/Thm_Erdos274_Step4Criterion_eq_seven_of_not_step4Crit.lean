-- Prove2me | Theorems.hex_87.hex_67.Thm_Erdos274_Step4Criterion_eq_seven_of_not_step4Crit
-- name    : Erdos274.Step4Criterion.eq_seven_of_not_step4Crit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:24.020798+00:00
-- url     : https://prove2.me/theorems/87678e27-4b2a-50a2-b11f-ee37a8fdfdc2
-- title:
--   Step4 Criterion: eq seven of not step4 Crit
-- statement:
--   A prime `p ≥ 5` at which the criterion fails is `7`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L474-L476
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L474-L476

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

theorem Erdos274.Step4Criterion.eq_seven_of_not_step4Crit {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hc : ¬ step4Crit p) : p = 7 := by sorry
