-- Prove2me | Theorems.hex_bf.hex_57.Thm_Scott1980_Neighborhood_Exercise624_mem_gTok_iUnion
-- name    : Scott1980.Neighborhood.Exercise624.mem_gTok_iUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:45.029801+00:00
-- url     : https://prove2.me/theorems/bf5700b6-10cc-5543-abd5-2756f13e4404
-- title:
--   Exercise624: mem g Tok i Union
-- statement:
--   **Additivity of `gTok`.** Every token of `gTok (⋃ₙ aₙ) (⋃ₙ bₙ)` already lies in some
--   `gTok aₙ bₙ` — each token references at most one coordinate.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L99-L106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L99-L106

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.mem_gTok_iUnion {a b : ℕ → Set Str} {w : Str}
    (hw : w ∈ gTok (⋃ n, a n) (⋃ n, b n)) : ∃ n, w ∈ gTok (a n) (b n) := by sorry
