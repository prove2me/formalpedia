-- Prove2me | Theorems.hex_95.hex_14.Thm_Scott1980_Neighborhood_toApproxMap_principal_mem
-- name    : Scott1980.Neighborhood.toApproxMap_principal_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:07.376585+00:00
-- url     : https://prove2.me/theorems/95144518-4758-5426-a781-0105c01bee9f
-- title:
--   Neighborhood: to Approx Map principal mem
-- statement:
--   The least map of a function-space neighbourhood `G` — `toApproxMap ↑G` — belongs to `G`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L72-L78
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L72-L78

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.toApproxMap_principal_mem {G : Set (ApproximableMap V₀ V₁)}
    (hG : (funSpace V₀ V₁).mem G) : toApproxMap ((funSpace V₀ V₁).principal hG) ∈ G := by sorry
