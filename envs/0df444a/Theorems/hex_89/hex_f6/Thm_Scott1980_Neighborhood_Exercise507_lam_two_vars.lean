-- Prove2me | Theorems.hex_89.hex_f6.Thm_Scott1980_Neighborhood_Exercise507_lam_two_vars
-- name    : Scott1980.Neighborhood.Exercise507.lam_two_vars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:25:09.229919+00:00
-- url     : https://prove2.me/theorems/89f6c85a-2b46-4c2c-85c8-6fcc2aa854c3
-- title:
--   Exercise507: lam two vars
-- statement:
--   **Two-variable abstraction.** `λx, y. τ` is `curry`, characterised by `(curry g)(x)(y) = g⟨x, y⟩`.
--   It binds one variable `x` and returns the one-variable function `λy. g⟨x, y⟩`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L81-L83
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L81-L83

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}

theorem Scott1980.Neighborhood.Exercise507.lam_two_vars (g : ApproximableMap (prod V₀ V₁) V₂) (x : V₀.Element) (y : V₁.Element) :
    (toApproxMap ((curry g).toElementMap x)).toElementMap y = g.toElementMap (pair x y) := by sorry
