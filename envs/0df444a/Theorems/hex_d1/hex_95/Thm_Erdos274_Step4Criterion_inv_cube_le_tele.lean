-- Prove2me | Theorems.hex_d1.hex_95.Thm_Erdos274_Step4Criterion_inv_cube_le_tele
-- name    : Erdos274.Step4Criterion.inv_cube_le_tele
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:11.444733+00:00
-- url     : https://prove2.me/theorems/d195d189-2b4f-54a7-a809-3d172b396a76
-- title:
--   Step4 Criterion: inv cube le tele
-- statement:
--   The telescoping step `(a+1)⁻³ ≤ 1/(2a²) − 1/(2(a+1)²)`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L293-L298
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L293-L298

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

theorem Erdos274.Step4Criterion.inv_cube_le_tele (a : ℚ) (ha : 1 ≤ a) :
    ((a + 1) ^ 3)⁻¹ ≤ 1 / (2 * a ^ 2) - 1 / (2 * (a + 1) ^ 2) := by sorry
