-- Prove2me | Theorems.hex_a8.hex_44.Thm_Erdos274_Step4Criterion_step4Crit_of_le_thirtyone
-- name    : Erdos274.Step4Criterion.step4Crit_of_le_thirtyone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:49.770525+00:00
-- url     : https://prove2.me/theorems/a8443000-009e-409f-89c5-e825bb62e6f1
-- title:
--   Step4 Criterion: step4 Crit of le thirtyone
-- statement:
--   The Step4 Criterion construction uses the step4 Crit of le thirtyone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L66-L103
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L66-L103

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

theorem Erdos274.Step4Criterion.step4Crit_of_le_thirtyone {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h31 : p ≤ 31)
    (h7 : p ≠ 7) : step4Crit p := by sorry
