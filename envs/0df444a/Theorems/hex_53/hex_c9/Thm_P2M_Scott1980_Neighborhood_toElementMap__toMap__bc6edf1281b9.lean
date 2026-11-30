-- Prove2me | Theorems.hex_53.hex_c9.Thm_P2M_Scott1980_Neighborhood_toElementMap__toMap__bc6edf1281b9
-- name    : P2M_Scott1980_Neighborhood_toElementMap__toMap__bc6edf1281b9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:02:30.984699+00:00
-- url     : https://prove2.me/theorems/53c944e7-f54c-49a8-b836-17c20a1166f8
-- title:
--   P2 M Scott1980 Neighborhood to Element Map  to Map  bc6edf1281b9: P2 M Scott1980 Neighborhood to Element Map  to Map  bc6edf1281b9
-- statement:
--   **Theorem 3.5 (elementwise) (Scott 1981, PRG-19).** The two-variable elementwise map of
--   `toMap₂ f` is `f` evaluated at the pairing: `(toMap₂ f)(x, y) = f(⟨x, y⟩)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L552-L560
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Product.lean#L552-L560

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}
open ApproximableMap

theorem P2M_Scott1980_Neighborhood_toElementMap__toMap__bc6edf1281b9 (f : ApproximableMap (prod V₀ V₁) V₂) (x : V₀.Element) (y : V₁.Element) :
    (toMap₂ f).toElementMap₂ x y = f.toElementMap (pair x y) := by sorry

alias «Scott1980».«Neighborhood».«toElementMap₂_toMap₂» := P2M_Scott1980_Neighborhood_toElementMap__toMap__bc6edf1281b9
