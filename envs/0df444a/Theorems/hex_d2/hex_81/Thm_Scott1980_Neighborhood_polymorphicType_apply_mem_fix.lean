-- Prove2me | Theorems.hex_d2.hex_81.Thm_Scott1980_Neighborhood_polymorphicType_apply_mem_fix
-- name    : Scott1980.Neighborhood.polymorphicType_apply_mem_fix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:19:35.880887+00:00
-- url     : https://prove2.me/theorems/d281dc58-fc0e-4747-95e2-78e99fefd809
-- title:
--   Neighborhood: polymorphic Type apply mem fix
-- statement:
--   **The exercise's own justification, formalized**: "whenever `t` is a finitary projection, then
--   so is `d(t)`" — in fact, for `d` a polymorphic type, `d(z) ∈ Fix(subU)` for *every* `z`, not just
--   for `z` a "type".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L219-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L219-L222

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.polymorphicType_apply_mem_fix {d : ApproximableMap U U} (hd : IsPolymorphicType d)
    (z : U.Element) : subU.toElementMap (d.toElementMap z) = d.toElementMap z := by sorry
