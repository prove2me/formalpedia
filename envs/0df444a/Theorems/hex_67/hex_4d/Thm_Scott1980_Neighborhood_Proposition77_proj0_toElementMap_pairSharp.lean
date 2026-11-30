-- Prove2me | Theorems.hex_67.hex_4d.Thm_Scott1980_Neighborhood_Proposition77_proj0_toElementMap_pairSharp
-- name    : Scott1980.Neighborhood.Proposition77.proj0_toElementMap_pairSharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:54.325321+00:00
-- url     : https://prove2.me/theorems/674d6b46-5177-59aa-9bda-2843e39817ea
-- title:
--   Proposition77: proj0 to Element Map pair Sharp
-- statement:
--   **`proj0Map` really is the first projection of the pair part:** `proj₀(⟨x, y⟩^§) = x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L158-L175
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L158-L175

import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.proj0_toElementMap_pairSharp (x y : (Dsharp D hD).Element) :
    (proj0Map hD).toElementMap (pairSharp D hD x y) = x := by sorry
