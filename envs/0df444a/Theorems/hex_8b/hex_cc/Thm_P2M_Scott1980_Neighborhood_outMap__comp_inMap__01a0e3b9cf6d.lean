-- Prove2me | Theorems.hex_8b.hex_cc.Thm_P2M_Scott1980_Neighborhood_outMap__comp_inMap__01a0e3b9cf6d
-- name    : P2M_Scott1980_Neighborhood_outMap__comp_inMap__01a0e3b9cf6d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:32.198527+00:00
-- url     : https://prove2.me/theorems/8bccb14d-f53d-51e9-b82f-40429510cd99
-- title:
--   P2 M Scott1980 Neighborhood out Map  comp in Map  01a0e3b9cf6d: P2 M Scott1980 Neighborhood out Map  comp in Map  01a0e3b9cf6d
-- statement:
--   **`out₀ ∘ in₁ = const ⊥`.** A right-injected element carries no left-hand information.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L196-L211
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise819.lean#L196-L211

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_outMap__comp_inMap__01a0e3b9cf6d :
    (outMap₀ (V₀ := V₀) (V₁ := V₁) (h₀ := h₀) (h₁ := h₁)).comp
        (inMap₁ (h₀ := h₀) (h₁ := h₁)) = constMap V₁ V₀.bot := by sorry

alias «Scott1980».«Neighborhood».«outMap₀_comp_inMap₁» := P2M_Scott1980_Neighborhood_outMap__comp_inMap__01a0e3b9cf6d
