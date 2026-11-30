-- Prove2me | Theorems.hex_61.hex_49.Thm_Erdos274_SevenInstance_ratioN_real
-- name    : Erdos274.SevenInstance.ratioN_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:14.461077+00:00
-- url     : https://prove2.me/theorems/61492e43-2d6f-524b-873a-76805f64604a
-- title:
--   Seven Instance: ratio N real
-- statement:
--   The Seven Instance construction uses the ratio N real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenInstance.lean#L75-L75
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenInstance.lean#L75-L75

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal

theorem Erdos274.SevenInstance.ratioN_real (k : Fin 4) : (ratioN q k : ℝ) = (q k : ℝ)⁻¹ := by sorry
