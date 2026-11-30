-- Prove2me | Theorems.hex_7c.hex_92.Thm_Scott1980_Neighborhood_Proposition77_proj1_toElementMap_pairSharp
-- name    : Scott1980.Neighborhood.Proposition77.proj1_toElementMap_pairSharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:22:50.161009+00:00
-- url     : https://prove2.me/theorems/7c92f7b0-3889-571b-a305-4e0800a91a51
-- title:
--   Proposition77: proj1 to Element Map pair Sharp
-- statement:
--   **`proj1Map` really is the second projection of the pair part:** `proj₁(⟨x, y⟩^§) = y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L107-L124
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717.lean#L107-L124

import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.proj1_toElementMap_pairSharp (x y : (Dsharp D hD).Element) :
    (proj1Map hD).toElementMap (pairSharp D hD x y) = y := by sorry
