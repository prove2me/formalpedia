-- Prove2me | Theorems.hex_88.hex_62.Thm_Scott1980_Neighborhood_ExampleB_prepend_univ
-- name    : Scott1980.Neighborhood.ExampleB.prepend_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:38.8082+00:00
-- url     : https://prove2.me/theorems/8862e3f7-9e57-5399-82ab-512419518019
-- title:
--   Example B: prepend univ
-- statement:
--   `σΣ* = σ·Σ*`: prepending `σ` to the whole space recovers the cone of `σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L137-L144
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L137-L144

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.prepend_univ (σ : Str) : prepend σ Set.univ = cone σ := by sorry
