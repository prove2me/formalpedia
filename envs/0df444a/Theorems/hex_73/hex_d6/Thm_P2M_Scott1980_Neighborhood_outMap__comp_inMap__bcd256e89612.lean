-- Prove2me | Theorems.hex_73.hex_d6.Thm_P2M_Scott1980_Neighborhood_outMap__comp_inMap__bcd256e89612
-- name    : P2M_Scott1980_Neighborhood_outMap__comp_inMap__bcd256e89612
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:17:50.391237+00:00
-- url     : https://prove2.me/theorems/73d66fe0-eb82-5542-a11b-09c0a997a0ba
-- title:
--   P2 M Scott1980 Neighborhood out Map  comp in Map  bcd256e89612: P2 M Scott1980 Neighborhood out Map  comp in Map  bcd256e89612
-- statement:
--   **Exercise 3.18 (Scott 1981, PRG-19).** `out₀ ∘ in₀ = I_{𝒟₀}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L386-L400
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L386-L400

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Definitions.hex_e4.hex_4d.Def_Scott1980_Neighborhood_Exercise318
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β)
variable {V₀ V₁}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem P2M_Scott1980_Neighborhood_outMap__comp_inMap__bcd256e89612 :
    (outMap₀ (V₀ := V₀) (V₁ := V₁) (h₀ := h₀) (h₁ := h₁)).comp inMap₀ = idMap V₀ := by sorry

alias «Scott1980».«Neighborhood».«outMap₀_comp_inMap₀» := P2M_Scott1980_Neighborhood_outMap__comp_inMap__bcd256e89612
