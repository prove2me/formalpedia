-- Prove2me | Theorems.hex_4e.hex_ae.Thm_Scott1980_Neighborhood_triSys_triple_mem
-- name    : Scott1980.Neighborhood.triSys.triple_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:11:07.801894+00:00
-- url     : https://prove2.me/theorems/4eae5642-d636-5546-9cfb-aa891bb19563
-- title:
--   tri Sys: triple mem
-- statement:
--   The tri Sys construction uses the triple mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L206-L212
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L206-L212

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.triSys

theorem Scott1980.Neighborhood.triSys.triple_mem : ∀ i, i < 3 → triple i ∈ family := by sorry
