-- Prove2me | Theorems.hex_c6.hex_21.Thm_Scott1980_Neighborhood_iterPresentation_X
-- name    : Scott1980.Neighborhood.iterPresentation_X
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:38.276713+00:00
-- url     : https://prove2.me/theorems/c6216420-2ea4-5018-8809-2c7cdfb05315
-- title:
--   Neighborhood: iter Presentation X
-- statement:
--   The Neighborhood construction uses the iter Presentation X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1739-L1739
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1739-L1739

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
open Domain.Recursive
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
variable {P}

theorem Scott1980.Neighborhood.iterPresentation_X (t : ℕ) : (iterPresentation P).X t = iterEnum P t := by sorry

attribute [defeq] Scott1980.Neighborhood.iterPresentation_X
