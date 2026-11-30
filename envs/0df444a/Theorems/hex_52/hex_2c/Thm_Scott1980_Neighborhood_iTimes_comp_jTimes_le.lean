-- Prove2me | Theorems.hex_52.hex_2c.Thm_Scott1980_Neighborhood_iTimes_comp_jTimes_le
-- name    : Scott1980.Neighborhood.iTimes_comp_jTimes_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:32:05.066846+00:00
-- url     : https://prove2.me/theorems/522c3a57-19fb-4c9c-b1f7-0f1f36abb9f2
-- title:
--   Neighborhood: i Times comp j Times le
-- statement:
--   The Neighborhood construction uses the i Times comp j Times le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition89.lean#L111-L112
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition89.lean#L111-L112

import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326

theorem Scott1980.Neighborhood.iTimes_comp_jTimes_le : iTimes.comp jTimes ≤ idMap U := by sorry
