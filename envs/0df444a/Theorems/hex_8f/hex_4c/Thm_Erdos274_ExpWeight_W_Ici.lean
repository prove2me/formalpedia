-- Prove2me | Theorems.hex_8f.hex_4c.Thm_Erdos274_ExpWeight_W_Ici
-- name    : Erdos274.ExpWeight.W_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:52.417889+00:00
-- url     : https://prove2.me/theorems/8f4c65f0-295c-463c-991f-d046886629f1
-- title:
--   Exp Weight: W Ici
-- statement:
--   A single translate: `W(y + ℕⁿ) = w(y)·W(ℕⁿ)`, the mass of the principal
--   up-set of `y`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L131-L135
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/ExpWeight.lean#L131-L135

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

theorem Erdos274.ExpWeight.W_Ici (y : ι → ℕ) : W r (Ici y) = w r y * W r univ := by sorry
