-- Prove2me | Theorems.hex_4b.hex_8b.Thm_Scott1980_Neighborhood_RatInterval_filterAt_injective
-- name    : Scott1980.Neighborhood.RatInterval.filterAt_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:44:42.31807+00:00
-- url     : https://prove2.me/theorems/4b8bd56f-9988-53fa-bc32-0f2ddd29cab8
-- title:
--   Rat Interval: filter At injective
-- statement:
--   **Exercise 1.17 — `ℝ ↪ |𝒟|`.** Distinct reals give distinct point filters: between any two
--   reals lies a rational interval separating them.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise117.lean#L104-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise117.lean#L104-L120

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

theorem Scott1980.Neighborhood.RatInterval.filterAt_injective {s t : ℝ} (h : filterAt s = filterAt t) : s = t := by sorry
