-- Prove2me | Theorems.hex_78.hex_de.Thm_Scott1980_Neighborhood_Theorem52_beta_abs
-- name    : Scott1980.Neighborhood.Theorem52.beta_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:48:55.098531+00:00
-- url     : https://prove2.me/theorems/78de62c9-d330-5769-8685-de7f2f89a1e8
-- title:
--   Theorem52: beta abs
-- statement:
--   **Theorem 5.2 (Scott 1981, PRG-19) — abstraction case (`inv` step).**
--   `(λx.λy.τ)(σ)(y) = τ[σ/x]` evaluated at `y`: the double-curry application law. The bound `y` is
--   carried inert past the substitution of `σ` for `x`, exactly Scott's
--   `(λx.λy.τ)(σ)(y) = (λx.τ)(σ)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem52.lean#L78-L82
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem52.lean#L78-L82

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_10.hex_09.Def_Scott1980_Neighborhood_Theorem52
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem52

theorem Scott1980.Neighborhood.Theorem52.beta_abs (g : ApproximableMap (prod (prod V₀ V₁) V₂) V₃) (v : V₀.Element) (σ : V₁.Element)
    (y : V₂.Element) :
    (toApproxMap ((toApproxMap ((curry (curry g)).toElementMap v)).toElementMap σ)).toElementMap y
      = g.toElementMap (pair (pair v σ) y) := by sorry
