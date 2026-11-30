-- Prove2me | Theorems.hex_ae.hex_13.Thm_Erdos274_ExpWeight_W_singleton
-- name    : Erdos274.ExpWeight.W_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:50.587746+00:00
-- url     : https://prove2.me/theorems/ae13ef1e-9746-55eb-b838-295c91d9592c
-- title:
--   Exp Weight: W singleton
-- statement:
--   The Exp Weight construction uses the W singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L106-L108
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L106-L108

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}

theorem Erdos274.ExpWeight.W_singleton (z : ι → ℕ) : W r {z} = w r z := by sorry
