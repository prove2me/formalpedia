-- Prove2me | Theorems.hex_81.hex_b0.Thm_exact_type_minima_for_full_remainder_weighted_chip_allocations
-- name    : exact_type_minima_for_full_remainder_weighted_chip_allocations
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:34:09.804137+00:00
-- url     : https://prove2.me/theorems/81b0dabd-ece3-5cce-acf3-c94345f0cd61
-- title:
--   Exact type minima in four weighted chip-allocation families
-- statement:
--   Fix q≥0. Each type has precisely m indistinguishable chips of the same positive real weight. There is one central track of load 1 and mq+m−1 outside tracks of load 2. The fewest types needed is q+3 for m=5, 7 and 11, and q+4 for m=13.
-- source:
--   Formalized research result, inventory entry P07-01.

import Definitions.hex_0f.hex_37.Def_B66P0701
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open ChipRemainder

theorem exact_type_minima_for_full_remainder_weighted_chip_allocations (q : ℕ) : ExactMinimum 5 (5*q+4) (q+3) ∧ ExactMinimum 7 (7*q+6) (q+3) ∧ ExactMinimum 11 (11*q+10) (q+3) ∧ ExactMinimum 13 (13*q+12) (q+4) := by sorry
