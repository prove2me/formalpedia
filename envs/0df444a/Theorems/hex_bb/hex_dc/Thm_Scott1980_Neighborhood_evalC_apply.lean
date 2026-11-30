-- Prove2me | Theorems.hex_bb.hex_dc.Thm_Scott1980_Neighborhood_evalC_apply
-- name    : Scott1980.Neighborhood.evalC_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:38:19.204948+00:00
-- url     : https://prove2.me/theorems/bbdce8c7-b094-55c5-9172-b7a32a90ae39
-- title:
--   Neighborhood: eval C apply
-- statement:
--   The Neighborhood construction uses the eval C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L109-L111
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L109-L111

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.evalC_apply (φ : (funSpace V₀ V₁).Element) (x : V₀.Element) :
    (evalC V₀ V₁).toElementMap (pair φ x) = (toApproxMap φ).toElementMap x := by sorry
