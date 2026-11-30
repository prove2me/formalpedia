-- Prove2me | Theorems.hex_6b.hex_17.Thm_P2M_Scott1980_Neighborhood_outMap__bot_le_b4588fc65c01
-- name    : P2M_Scott1980_Neighborhood_outMap__bot_le_b4588fc65c01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:02.79192+00:00
-- url     : https://prove2.me/theorems/6b172c98-562c-4d4a-96bd-d8874f0cdbb0
-- title:
--   P2 M Scott1980 Neighborhood out Map  bot le b4588fc65c01: P2 M Scott1980 Neighborhood out Map  bot le b4588fc65c01
-- statement:
--   `out₀(⊥) ≤ ⊥`: the basepoint carries no left-hand information.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L239-L245
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L239-L245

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

theorem P2M_Scott1980_Neighborhood_outMap__bot_le_b4588fc65c01 :
    (outMap₀ (h₀ := h₀) (h₁ := h₁)).toElementMap (sum V₀ V₁ h₀ h₁).bot ≤ V₀.bot := by sorry

alias «Scott1980».«Neighborhood».«outMap₀_bot_le» := P2M_Scott1980_Neighborhood_outMap__bot_le_b4588fc65c01
