-- Prove2me | Theorems.hex_a7.hex_b4.Thm_Scott1980_Neighborhood_Exercise119_a_inter_b
-- name    : Scott1980.Neighborhood.Exercise119.a_inter_b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:13.592134+00:00
-- url     : https://prove2.me/theorems/a7b4fe37-cc16-5fd5-8092-819534466eff
-- title:
--   Exercise119: a inter b
-- statement:
--   `{0,1} ∩ {1,2} = {1}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise119.lean#L80-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise119.lean#L80-L80

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_2a.hex_6e.Def_Scott1980_Neighborhood_Exercise119
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise119
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise119.a_inter_b : a ∩ b = ({1} : Set Tok) := by sorry
