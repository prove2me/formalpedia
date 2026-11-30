-- Prove2me | Theorems.hex_cd.hex_29.Thm_Scott1980_Neighborhood_jPlus_bot_eq_bot
-- name    : Scott1980.Neighborhood.jPlus_bot_eq_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:34:20.610557+00:00
-- url     : https://prove2.me/theorems/cd292ab9-25fa-5e55-9257-401ca2452ef4
-- title:
--   Neighborhood: j Plus bot eq bot
-- statement:
--   The Neighborhood construction uses the j Plus bot eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L254-L256
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L254-L256

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.jPlus_bot_eq_bot :
    jPlus.toElementMap U.bot = (sum U U U_mem_nonempty U_mem_nonempty).bot := by sorry
