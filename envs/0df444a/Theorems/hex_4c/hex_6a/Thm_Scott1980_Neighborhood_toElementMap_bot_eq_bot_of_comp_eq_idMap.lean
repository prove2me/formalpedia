-- Prove2me | Theorems.hex_4c.hex_6a.Thm_Scott1980_Neighborhood_toElementMap_bot_eq_bot_of_comp_eq_idMap
-- name    : Scott1980.Neighborhood.toElementMap_bot_eq_bot_of_comp_eq_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:35:43.917932+00:00
-- url     : https://prove2.me/theorems/4c6af42e-e6ea-4bf4-a9ab-7bd9fe4b5bba
-- title:
--   Neighborhood: to Element Map bot eq bot of comp eq id Map
-- statement:
--   **`j₊` sends `𝒰`'s bottom to `𝒰+𝒰`'s bottom.** General fact: if `j ∘ i = I_D`, then `j(E.bot)`
--   is a global lower bound of `|D|` (via `D.bot ≤ i(v)` monotone through `j`, landing on
--   `j(i(D.bot)) = D.bot` for `v := D.bot`), hence equals `D.bot` by antisymmetry with `bot_le`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L247-L252
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L247-L252

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_bot_eq_bot_of_comp_eq_idMap {i : ApproximableMap D E} {j : ApproximableMap E D}
    (hji : j.comp i = idMap D) : j.toElementMap E.bot = D.bot := by sorry
