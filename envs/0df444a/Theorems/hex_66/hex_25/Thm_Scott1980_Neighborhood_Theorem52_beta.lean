-- Prove2me | Theorems.hex_66.hex_25.Thm_Scott1980_Neighborhood_Theorem52_beta
-- name    : Scott1980.Neighborhood.Theorem52.beta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:48:46.356871+00:00
-- url     : https://prove2.me/theorems/66255bc0-343f-5f57-8080-d7169c543214
-- title:
--   Theorem52: beta
-- statement:
--   **Theorem 5.2 (Scott 1981, PRG-19) — β as a map equation.** Substituting the constant `σ` for
--   the bound variable: `(λx.τ)(σ) = τ[σ/x]`, where the left side first abstracts (`curry g`) then
--   applies to the constant `σ`, and the right side substitutes `σ` directly. Both are approximable
--   maps `Γ → 𝒟'` and they are equal.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem52.lean#L55-L62
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem52.lean#L55-L62

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_10.hex_09.Def_Scott1980_Neighborhood_Theorem52
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem52

theorem Scott1980.Neighborhood.Theorem52.beta (g : ApproximableMap (prod V₀ V₁) V₂) (σ : V₁.Element) :
    (evalMap V₁ V₂).comp (paired (curry g) (constMap V₀ σ))
      = g.comp (paired (idMap V₀) (constMap V₀ σ)) := by sorry
