-- Prove2me | Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
-- name    : Scott1980.Neighborhood.ApproximableMap.toElementMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:05.542965+00:00
-- url     : https://prove2.me/theorems/b13171b0-d188-58dd-9169-950122763efa
-- title:
--   Approximable Map: to Element Map comp
-- statement:
--   **Proposition 2.6(ii) (Scott 1981, PRG-19).** Composition of approximable mappings becomes
--   composition of the elementwise functions: `(g ∘ f)(x) = g(f(x))`. Both sides unfold to
--   `∃ Y X, x.mem X ∧ X f Y ∧ Y g Z`; the proof is a reassociation of existentials.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L275-L283
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L275-L283

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.toElementMap_comp (g : ApproximableMap V₁ V₂) (f : ApproximableMap V₀ V₁) (x : V₀.Element) :
    (g.comp f).toElementMap x = g.toElementMap (f.toElementMap x) := by sorry
