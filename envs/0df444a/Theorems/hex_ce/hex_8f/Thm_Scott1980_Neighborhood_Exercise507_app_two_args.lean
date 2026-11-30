-- Prove2me | Theorems.hex_ce.hex_8f.Thm_Scott1980_Neighborhood_Exercise507_app_two_args
-- name    : Scott1980.Neighborhood.Exercise507.app_two_args
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:24:53.042265+00:00
-- url     : https://prove2.me/theorems/ce8f0295-c06c-54d6-9b20-c0504a565487
-- title:
--   Exercise507: app two args
-- statement:
--   The combinator `σ(x, y)` (apply `σ : D₀ × D₁ → D₂` to two arguments) is expressed through the
--   *one-variable* curried form: `σ(⟨x, y⟩) = (curry σ)(x)(y)`. The right-hand side uses only
--   single-variable application.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L72-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L72-L75

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}

theorem Scott1980.Neighborhood.Exercise507.app_two_args (σ : ApproximableMap (prod V₀ V₁) V₂) (x : V₀.Element) (y : V₁.Element) :
    σ.toElementMap (pair x y) =
      (toApproxMap ((curry σ).toElementMap x)).toElementMap y := by sorry
