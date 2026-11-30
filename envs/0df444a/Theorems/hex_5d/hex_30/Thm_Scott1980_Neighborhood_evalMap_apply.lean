-- Prove2me | Theorems.hex_5d.hex_30.Thm_Scott1980_Neighborhood_evalMap_apply
-- name    : Scott1980.Neighborhood.evalMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:39:12.953136+00:00
-- url     : https://prove2.me/theorems/5d300869-00e4-5469-afef-cff012fde9be
-- title:
--   Neighborhood: eval Map apply
-- statement:
--   **Theorem 3.11(i) (Scott 1981, PRG-19).** `eval(⟨f, x⟩) = f(x)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L599-L601
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L599-L601

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.evalMap_apply (φ : (funSpace V₁ V₂).Element) (x : V₁.Element) :
    (evalMap V₁ V₂).toElementMap (pair φ x) = (toApproxMap φ).toElementMap x := by sorry
