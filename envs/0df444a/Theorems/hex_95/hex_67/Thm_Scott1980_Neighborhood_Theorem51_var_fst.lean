-- Prove2me | Theorems.hex_95.hex_67.Thm_Scott1980_Neighborhood_Theorem51_var_fst
-- name    : Scott1980.Neighborhood.Theorem51.var_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:43:49.833184+00:00
-- url     : https://prove2.me/theorems/95672941-1812-5c13-8bca-58290df096e0
-- title:
--   Theorem51: var fst
-- statement:
--   **Theorem 5.1, variable case (Scott 1981, PRG-19).** A free variable is interpreted by a
--   projection of the context; the projections are approximable with `p₀⟨x,y⟩ = x`, `p₁⟨x,y⟩ = y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L52-L53
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L52-L53

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51

theorem Scott1980.Neighborhood.Theorem51.var_fst (x : V₀.Element) (y : V₁.Element) :
    (proj₀ V₀ V₁).toElementMap (pair x y) = x := by sorry
