-- Prove2me | Theorems.hex_d9.hex_c9.Thm_Scott1980_Neighborhood_RatInterval_mem_filterAt
-- name    : Scott1980.Neighborhood.RatInterval.mem_filterAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:20.328867+00:00
-- url     : https://prove2.me/theorems/d9c94380-fda7-4a5b-8769-740bbbfcbfb6
-- title:
--   Rat Interval: mem filter At
-- statement:
--   The Rat Interval construction uses the mem filter At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise117.lean#L99-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise117.lean#L99-L100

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

theorem Scott1980.Neighborhood.RatInterval.mem_filterAt {t : ℝ} {X : Set ℝ} :
    (filterAt t).mem X ↔ ratIntervalMem X ∧ t ∈ X := by sorry
