-- Prove2me | Theorems.hex_4f.hex_2a.Thm_Scott1980_Neighborhood_presentedIntervals_append
-- name    : Scott1980.Neighborhood.presentedIntervals_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:47:14.019819+00:00
-- url     : https://prove2.me/theorems/4f2ae2e2-784c-5c8c-8fe6-7aa3dbae8b30
-- title:
--   Neighborhood: presented Intervals append
-- statement:
--   The Neighborhood construction uses the presented Intervals append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L262-L266
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L262-L266

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.CompleteLattice.Finset
import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.presentedIntervals_append (L1 L2 : List (ℚ × ℚ)) :
    presentedIntervals (L1 ++ L2) = presentedIntervals L1 ∪ presentedIntervals L2 := by sorry
