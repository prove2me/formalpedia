-- Prove2me | Theorems.hex_c9.hex_7a.Thm_Scott1980_Neighborhood_fixC_fixed
-- name    : Scott1980.Neighborhood.fixC_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:42:41.577829+00:00
-- url     : https://prove2.me/theorems/c97a8d44-23ee-5a87-8c01-98b60892d54c
-- title:
--   Neighborhood: fix C fixed
-- statement:
--   `fix(f) = f(fix(f))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L247-L249
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L247-L249

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.fixC_fixed (φ : (funSpace V V).Element) :
    (toApproxMap φ).toElementMap ((fixC V).toElementMap φ) = (fixC V).toElementMap φ := by sorry
