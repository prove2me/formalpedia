-- Prove2me | Theorems.hex_76.hex_6d.Thm_Scott1980_Neighborhood_which_bot_le
-- name    : Scott1980.Neighborhood.which_bot_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:51:15.216538+00:00
-- url     : https://prove2.me/theorems/766de651-dd43-4823-80b2-66dc38450c65
-- title:
--   Neighborhood: which bot le
-- statement:
--   `which(⊥) ≤ ⊥`: the basepoint carries no tag information. Only the third `whichGuard` disjunct
--   applies at `W = (sum V₀ V₁ h₀ h₁).master`, forcing the output to `master`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L231-L236
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L231-L236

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

theorem Scott1980.Neighborhood.which_bot_le :
    (whichMap V₀ V₁ h₀ h₁).toElementMap (sum V₀ V₁ h₀ h₁).bot ≤ Example23.botElt := by sorry
