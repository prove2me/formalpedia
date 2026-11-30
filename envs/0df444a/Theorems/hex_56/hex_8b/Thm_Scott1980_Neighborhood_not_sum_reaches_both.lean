-- Prove2me | Theorems.hex_56.hex_8b.Thm_Scott1980_Neighborhood_not_sum_reaches_both
-- name    : Scott1980.Neighborhood.not_sum_reaches_both
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:31:45.924262+00:00
-- url     : https://prove2.me/theorems/568b31e4-1014-5f13-9585-ca81bf5c8bd7
-- title:
--   Neighborhood: not sum reaches both
-- statement:
--   No element of `𝒟₀+𝒟₁` reaches into both the left and the right copy (Exercise 3.18's
--   disjointness `inj₀_inter_inj₁`, plus `not_sum_mem_empty`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L219-L227
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L219-L227

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.not_sum_reaches_both {γ δ} {V₀ : NeighborhoodSystem γ} {V₁ : NeighborhoodSystem δ}
    {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}
    {w : (sum V₀ V₁ h₀ h₁).Element} (hL : ∃ X, V₀.mem X ∧ w.mem (inj₀ X))
    (hR : ∃ Y, V₁.mem Y ∧ w.mem (inj₁ Y)) : False := by sorry
