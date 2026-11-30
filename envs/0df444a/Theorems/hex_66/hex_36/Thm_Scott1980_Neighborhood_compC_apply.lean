-- Prove2me | Theorems.hex_66.hex_36.Thm_Scott1980_Neighborhood_compC_apply
-- name    : Scott1980.Neighborhood.compC_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:55.158163+00:00
-- url     : https://prove2.me/theorems/66369a5c-2915-5ca3-a95c-f27a0de3c409
-- title:
--   Neighborhood: comp C apply
-- statement:
--   The Neighborhood construction uses the comp C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L181-L186
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L181-L186

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.compC_apply (φ : (funSpace V₁ V₂).Element) (ψ : (funSpace V₀ V₁).Element) (x : V₀.Element) :
    (toApproxMap ((compC V₀ V₁ V₂).toElementMap (pair φ ψ))).toElementMap x
      = (toApproxMap φ).toElementMap ((toApproxMap ψ).toElementMap x) := by sorry
