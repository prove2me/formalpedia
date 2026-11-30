-- Prove2me | Theorems.hex_68.hex_b7.Thm_Scott1980_Neighborhood_isoProj_comp_isoInj
-- name    : Scott1980.Neighborhood.isoProj_comp_isoInj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:22:48.647968+00:00
-- url     : https://prove2.me/theorems/68b79fb0-cff7-4f8e-bc65-45bf645989fa
-- title:
--   Neighborhood: iso Proj comp iso Inj
-- statement:
--   `isoProj ∘ isoInj = I_D` (Theorem 2.7's `toElementMap_ofIso`, both ways, plus `OrderIso.symm_apply_apply`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L67-L73
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L67-L73

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.isoProj_comp_isoInj : (isoProj P).comp (isoInj P) = idMap D := by sorry
