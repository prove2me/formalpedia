-- Prove2me | Theorems.hex_ca.hex_0a.Thm_Scott1980_Neighborhood_toElementMap_prodMap
-- name    : Scott1980.Neighborhood.toElementMap_prodMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:24.214128+00:00
-- url     : https://prove2.me/theorems/ca0aab84-1c65-58e8-8047-4536b440ba32
-- title:
--   Neighborhood: to Element Map prod Map
-- statement:
--   **Exercise 3.19 (Scott 1981, PRG-19).** `(f × g)(w) = ⟨f(w₀), g(w₁)⟩` for every product element
--   `w` (so in particular `(f × g)(⟨x, y⟩) = ⟨f(x), g(y)⟩`, equation (i)).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319.lean#L45-L49
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319.lean#L45-L49

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.toElementMap_prodMap (f : ApproximableMap V₀ V₀') (g : ApproximableMap V₁ V₁')
    (w : (prod V₀ V₁).Element) :
    (prodMap f g).toElementMap w = pair (f.toElementMap w.fst) (g.toElementMap w.snd) := by sorry
