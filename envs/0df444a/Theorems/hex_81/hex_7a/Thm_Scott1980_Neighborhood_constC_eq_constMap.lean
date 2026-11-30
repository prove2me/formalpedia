-- Prove2me | Theorems.hex_81.hex_7a.Thm_Scott1980_Neighborhood_constC_eq_constMap
-- name    : Scott1980.Neighborhood.constC_eq_constMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:39:42.373144+00:00
-- url     : https://prove2.me/theorems/817a84bb-2232-536c-8b99-0850bb69a74e
-- title:
--   Neighborhood: const C eq const Map
-- statement:
--   `const(k)` is the constant map `constMap` of Lemma 3.6.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L125-L129
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L125-L129

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.constC_eq_constMap (k : V₁.Element) :
    toApproxMap ((constC V₀ V₁).toElementMap k) = constMap V₀ k := by sorry
