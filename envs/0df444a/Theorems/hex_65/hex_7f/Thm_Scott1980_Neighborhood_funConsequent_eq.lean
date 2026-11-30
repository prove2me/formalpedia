-- Prove2me | Theorems.hex_65.hex_7f.Thm_Scott1980_Neighborhood_funConsequent_eq
-- name    : Scott1980.Neighborhood.funConsequent_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:34.081043+00:00
-- url     : https://prove2.me/theorems/657fd738-ee2a-52f7-a2aa-3c09a9d0585a
-- title:
--   Neighborhood: fun Consequent eq
-- statement:
--   The consequent of Prop 3.9(i), rewritten from `interList` to `interFrom` form.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L574-L577
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L574-L577

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.funConsequent_eq (sub : List ℕ) :
    interList V₁.master (sub.map (fun e => P₁.X e.unpair.2))
      = interFrom P₁ V₁.master (sub.map (fun e => e.unpair.2)) := by sorry
