-- Prove2me | Theorems.hex_8e.hex_31.Thm_Scott1980_Neighborhood_ExampleB_prepend_mono
-- name    : Scott1980.Neighborhood.ExampleB.prepend_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:08:40.767859+00:00
-- url     : https://prove2.me/theorems/8e31c9e4-4970-4aae-b32b-e6a18e4a0176
-- title:
--   Example B: prepend mono
-- statement:
--   **Prepending is monotone.** `X' ⊆ X → σX' ⊆ σX` (Exercise 2.16's `sigmaMap` uses this for
--   its `mono` clause; `sigmaElt_append` uses it to transport the up-closure through composition).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L132-L134
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L132-L134

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.prepend_mono (σ : Str) {X X' : Set Str} (h : X' ⊆ X) : prepend σ X' ⊆ prepend σ X := by sorry
