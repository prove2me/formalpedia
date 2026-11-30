-- Prove2me | Theorems.hex_58.hex_35.Thm_P2M_Scott1980_Neighborhood_Exercise507_curry__apply_3475e26d21db
-- name    : P2M_Scott1980_Neighborhood_Exercise507_curry__apply_3475e26d21db
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:26:04.571141+00:00
-- url     : https://prove2.me/theorems/5835e129-dd0a-4632-a9dd-d34e19636f7b
-- title:
--   P2 M Scott1980 Neighborhood Exercise507 curry  apply 3475e26d21db: P2 M Scott1980 Neighborhood Exercise507 curry  apply 3475e26d21db
-- statement:
--   The defining equation of `curry₃`: `(λx, y, z. g)(x)(y)(z) = g⟨⟨x, y⟩, z⟩`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L100-L104
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L100-L104

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}

theorem P2M_Scott1980_Neighborhood_Exercise507_curry__apply_3475e26d21db (g : ApproximableMap (prod (prod V₀ V₁) V₂) V₃)
    (x : V₀.Element) (y : V₁.Element) (z : V₂.Element) :
    (toApproxMap ((toApproxMap ((curry₃ g).toElementMap x)).toElementMap y)).toElementMap z =
      g.toElementMap (pair (pair x y) z) := by sorry

alias «Scott1980».«Neighborhood».«Exercise507».«curry₃_apply» := P2M_Scott1980_Neighborhood_Exercise507_curry__apply_3475e26d21db
