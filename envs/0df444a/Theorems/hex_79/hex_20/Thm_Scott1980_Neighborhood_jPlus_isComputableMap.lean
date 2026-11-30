-- Prove2me | Theorems.hex_79.hex_20.Thm_Scott1980_Neighborhood_jPlus_isComputableMap
-- name    : Scott1980.Neighborhood.jPlus_isComputableMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:37:42.039784+00:00
-- url     : https://prove2.me/theorems/792005fc-db37-50c4-a575-53c8fa934ecd
-- title:
--   Neighborhood: j Plus is Computable Map
-- statement:
--   The Neighborhood construction uses the j Plus is Computable Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition89.lean#L97-L98
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition89.lean#L97-L98

import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326

theorem Scott1980.Neighborhood.jPlus_isComputableMap : IsComputableMap UComputablePresentation sumUUPresentation jPlus := by sorry
