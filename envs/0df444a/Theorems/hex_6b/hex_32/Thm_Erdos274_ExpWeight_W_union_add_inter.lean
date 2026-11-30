-- Prove2me | Theorems.hex_6b.hex_32.Thm_Erdos274_ExpWeight_W_union_add_inter
-- name    : Erdos274.ExpWeight.W_union_add_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:32:25.491561+00:00
-- url     : https://prove2.me/theorems/6b32e470-f755-598a-82ca-284db78a6300
-- title:
--   Exp Weight: W union add inter
-- statement:
--   Inclusion–exclusion for two sets, in the additive form `ℝ≥0∞` wants.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L90-L93
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L90-L93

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

theorem Erdos274.ExpWeight.W_union_add_inter (S T : Set (ι → ℕ)) :
    W r (S ∪ T) + W r (S ∩ T) = W r S + W r T := by sorry
