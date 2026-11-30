-- Prove2me | Theorems.hex_61.hex_ae.Thm_Scott1980_Neighborhood_Exercise123_greedyElement_mem_Y
-- name    : Scott1980.Neighborhood.Exercise123.greedyElement_mem_Y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:03.26211+00:00
-- url     : https://prove2.me/theorems/61aef535-ea35-59cd-8f54-18bf59ec0e3e
-- title:
--   Exercise123: greedy Element mem Y
-- statement:
--   Every `Yₙ` belongs to the greedy element.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L185-L186
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise123.lean#L185-L186

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
variable (henum : ∀ n, V.mem (enum n))
include henum

theorem Scott1980.Neighborhood.Exercise123.greedyElement_mem_Y (n : ℕ) : (greedyElement V enum henum).mem (Y V enum n) := by sorry
