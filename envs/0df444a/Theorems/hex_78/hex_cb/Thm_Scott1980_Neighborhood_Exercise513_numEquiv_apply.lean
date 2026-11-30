-- Prove2me | Theorems.hex_78.hex_cb.Thm_Scott1980_Neighborhood_Exercise513_numEquiv_apply
-- name    : Scott1980.Neighborhood.Exercise513.numEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:47:08.067491+00:00
-- url     : https://prove2.me/theorems/78cb60b1-7acd-5149-93e8-a9c167f48e31
-- title:
--   Exercise513: num Equiv apply
-- statement:
--   The Exercise513 construction uses the num Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise513.lean#L194-L194
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise513.lean#L194-L194

import Mathlib.Logic.Equiv.Nat
import Mathlib.Order.Hom.Set
import Mathlib.Data.Set.Image
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise513.numEquiv_apply (p : ℕ × ℕ) : numEquiv p = num p.1 p.2 := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise513.numEquiv_apply
