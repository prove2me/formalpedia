-- Prove2me | Theorems.hex_9e.hex_bc.Thm_Erdos274_Step4Criterion_piBelow_eight
-- name    : Erdos274.Step4Criterion.piBelow_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:13.683803+00:00
-- url     : https://prove2.me/theorems/9ebcdd0a-af73-4697-9319-f88bf2063b3a
-- title:
--   Step4 Criterion: pi Below eight
-- statement:
--   `Π₈ = 35/8`, the definition evaluated.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L274-L277
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L274-L277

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

theorem Erdos274.Step4Criterion.piBelow_eight : piBelow 8 = 35 / 8 := by sorry
