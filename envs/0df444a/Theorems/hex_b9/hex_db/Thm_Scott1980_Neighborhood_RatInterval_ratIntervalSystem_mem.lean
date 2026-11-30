-- Prove2me | Theorems.hex_b9.hex_db.Thm_Scott1980_Neighborhood_RatInterval_ratIntervalSystem_mem
-- name    : Scott1980.Neighborhood.RatInterval.ratIntervalSystem_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:14.949181+00:00
-- url     : https://prove2.me/theorems/b9dbdd99-b5e8-5c5e-bd78-5f2c190290c9
-- title:
--   Rat Interval: rat Interval System mem
-- statement:
--   The Rat Interval construction uses the rat Interval System mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise117.lean#L83-L84
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise117.lean#L83-L84

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import Definitions.hex_38.hex_ff.Def_Scott1980_Neighborhood_Exercise117
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.RatInterval
open NeighborhoodSystem

theorem Scott1980.Neighborhood.RatInterval.ratIntervalSystem_mem {X : Set ℝ} :
    ratIntervalSystem.mem X ↔ ratIntervalMem X := by sorry
