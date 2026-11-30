-- Prove2me | Theorems.hex_85.hex_21.Thm_Scott1980_Neighborhood_Exercise718_EffectivelyIsomorphic_isomorphic
-- name    : Scott1980.Neighborhood.Exercise718.EffectivelyIsomorphic.isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:49:42.608131+00:00
-- url     : https://prove2.me/theorems/852162c1-6e86-593c-9006-027ba741cbf0
-- title:
--   Effectively Isomorphic: isomorphic
-- statement:
--   **Exercise 7.18 — effective isomorphism implies domain isomorphism.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise718.lean#L119-L122
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise718.lean#L119-L122

import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise718
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β : Type*}

theorem Scott1980.Neighborhood.Exercise718.EffectivelyIsomorphic.isomorphic {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
    {P : ComputablePresentation V} {Q : ComputablePresentation W}
    (h : EffectivelyIsomorphic P Q) : V ≅ᴰ W := by sorry
