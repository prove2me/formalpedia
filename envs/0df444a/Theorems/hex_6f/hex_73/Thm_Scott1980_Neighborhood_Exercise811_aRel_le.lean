-- Prove2me | Theorems.hex_6f.hex_73.Thm_Scott1980_Neighborhood_Exercise811_aRel_le
-- name    : Scott1980.Neighborhood.Exercise811.aRel_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:32.832132+00:00
-- url     : https://prove2.me/theorems/6f739a4b-5ee9-5d5e-b63b-a0e37cd81fa2
-- title:
--   Exercise811: a Rel le
-- statement:
--   The Exercise811 construction uses the a Rel le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L117-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L117-L120

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_bf.hex_8b.Def_Scott1980_Neighborhood_Exercise811
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise811
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise811.aRel_le {r s : ℚ} (h : r < s ∨ (r = 1 ∧ s = 1)) : r ≤ s := by sorry
