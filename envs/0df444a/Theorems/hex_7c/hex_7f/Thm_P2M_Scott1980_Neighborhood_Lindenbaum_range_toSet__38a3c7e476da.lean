-- Prove2me | Theorems.hex_7c.hex_7f.Thm_P2M_Scott1980_Neighborhood_Lindenbaum_range_toSet__38a3c7e476da
-- name    : P2M_Scott1980_Neighborhood_Lindenbaum_range_toSet__38a3c7e476da
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:25:12.083312+00:00
-- url     : https://prove2.me/theorems/7c7ffacb-cb84-53a1-bead-c09c1223430b
-- title:
--   P2 M Scott1980 Neighborhood Lindenbaum range to Set  38a3c7e476da: P2 M Scott1980 Neighborhood Lindenbaum range to Set  38a3c7e476da
-- statement:
--   The P2 M Scott1980 Neighborhood Lindenbaum range to Set  38a3c7e476da construction uses the P2 M Scott1980 Neighborhood Lindenbaum range to Set  38a3c7e476da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L271-L280
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L271-L280

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem P2M_Scott1980_Neighborhood_Lindenbaum_range_toSet__38a3c7e476da :
    Set.range Lindenbaum.toSet' = {Y | GeneratedBy genPoint Y} := by sorry

alias «Scott1980».«Neighborhood».«Lindenbaum».«range_toSet'» := P2M_Scott1980_Neighborhood_Lindenbaum_range_toSet__38a3c7e476da
