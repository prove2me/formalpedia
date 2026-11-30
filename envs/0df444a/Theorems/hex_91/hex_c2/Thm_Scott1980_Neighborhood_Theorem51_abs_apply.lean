-- Prove2me | Theorems.hex_91.hex_c2.Thm_Scott1980_Neighborhood_Theorem51_abs_apply
-- name    : Scott1980.Neighborhood.Theorem51.abs_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:47:57.99499+00:00
-- url     : https://prove2.me/theorems/91c23136-3902-5cca-a773-2de6d63d62eb
-- title:
--   Theorem51: abs apply
-- statement:
--   **Theorem 5.1, abstraction case (Scott 1981, PRG-19).** If `⟦σ⟧ : Γ × 𝒟ₙ → 𝒟'` is approximable,
--   then `λx.σ` is interpreted by `curry ⟦σ⟧ : Γ → (𝒟ₙ → 𝒟')` (approximable by Thm 3.12), with value
--   `(λx.σ)(v)(x) = σ(v, x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L89-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L89-L91

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51

theorem Scott1980.Neighborhood.Theorem51.abs_apply (g : ApproximableMap (prod V₀ V₁) V₂) (v : V₀.Element) (x : V₁.Element) :
    (toApproxMap ((curry g).toElementMap v)).toElementMap x = g.toElementMap (pair v x) := by sorry
