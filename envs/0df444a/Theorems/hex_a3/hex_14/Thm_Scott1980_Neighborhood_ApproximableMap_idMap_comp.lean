-- Prove2me | Theorems.hex_a3.hex_14.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_comp
-- name    : Scott1980.Neighborhood.ApproximableMap.idMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:19.613167+00:00
-- url     : https://prove2.me/theorems/a314e8f5-5ce8-5d0f-87d5-79c2de861dd5
-- title:
--   Approximable Map: id Map comp
-- statement:
--   **Theorem 2.5 — left identity law.** `I_{D₁} ∘ f = f`. (`→`: a witness `Y ⊆ Z` widens the output
--   of `f` by `f.mono`; `←`: take `Y = Z`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L226-L233
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L226-L233

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.idMap_comp (f : ApproximableMap V₀ V₁) : (idMap V₁).comp f = f := by sorry
