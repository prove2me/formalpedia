-- Prove2me | Theorems.hex_99.hex_77.Thm_Scott1980_Neighborhood_funpairC_eq_paired
-- name    : Scott1980.Neighborhood.funpairC_eq_paired
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:41:52.988866+00:00
-- url     : https://prove2.me/theorems/99774565-437c-5048-bb48-9efc8c5e7b7b
-- title:
--   Neighborhood: funpair C eq paired
-- statement:
--   `funpair(f)(g)` is the paired map `⟨f, g⟩` of Definition 3.3.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L229-L234
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L229-L234

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.funpairC_eq_paired (φ : (funSpace V₂ V₀).Element) (ψ : (funSpace V₂ V₁).Element) :
    toApproxMap ((toApproxMap ((funpairC V₀ V₁ V₂).toElementMap φ)).toElementMap ψ)
      = paired (toApproxMap φ) (toApproxMap ψ) := by sorry
