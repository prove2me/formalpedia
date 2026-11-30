-- Prove2me | Theorems.hex_9f.hex_55.Thm_Scott1980_Neighborhood_isoInj_comp_isoProj
-- name    : Scott1980.Neighborhood.isoInj_comp_isoProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:23:19.046344+00:00
-- url     : https://prove2.me/theorems/9f55b8ab-f3aa-4653-ae78-e5f286952773
-- title:
--   Neighborhood: iso Inj comp iso Proj
-- statement:
--   `isoInj ∘ isoProj = I_D''`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L76-L82
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L76-L82

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.isoInj_comp_isoProj : (isoInj P).comp (isoProj P) = idMap (DprimeUCode P) := by sorry
