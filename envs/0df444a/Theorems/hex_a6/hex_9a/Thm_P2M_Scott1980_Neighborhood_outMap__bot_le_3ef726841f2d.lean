-- Prove2me | Theorems.hex_a6.hex_9a.Thm_P2M_Scott1980_Neighborhood_outMap__bot_le_3ef726841f2d
-- name    : P2M_Scott1980_Neighborhood_outMap__bot_le_3ef726841f2d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:53:39.992685+00:00
-- url     : https://prove2.me/theorems/a69a0c81-79b8-422e-b14a-3fa1a45d33bd
-- title:
--   P2 M Scott1980 Neighborhood out Map  bot le 3ef726841f2d: P2 M Scott1980 Neighborhood out Map  bot le 3ef726841f2d
-- statement:
--   `out₁(⊥) ≤ ⊥`: the basepoint carries no right-hand information.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L248-L254
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L248-L254

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_outMap__bot_le_3ef726841f2d :
    (outMap₁ (h₀ := h₀) (h₁ := h₁)).toElementMap (sum V₀ V₁ h₀ h₁).bot ≤ V₁.bot := by sorry

alias «Scott1980».«Neighborhood».«outMap₁_bot_le» := P2M_Scott1980_Neighborhood_outMap__bot_le_3ef726841f2d
