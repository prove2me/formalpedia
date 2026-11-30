-- Prove2me | Theorems.hex_a3.hex_0a.Thm_Scott1980_Neighborhood_isRetraction_strictRetraction
-- name    : Scott1980.Neighborhood.isRetraction_strictRetraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:24:39.533678+00:00
-- url     : https://prove2.me/theorems/a30a28d5-def9-58dd-a712-7b661edf9131
-- title:
--   Neighborhood: is Retraction strict Retraction
-- statement:
--   The Neighborhood construction uses the is Retraction strict Retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L384-L393
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L384-L393

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isRetraction_strictRetraction : IsRetraction (strictRetraction (D := D) (E := E)) := by sorry
