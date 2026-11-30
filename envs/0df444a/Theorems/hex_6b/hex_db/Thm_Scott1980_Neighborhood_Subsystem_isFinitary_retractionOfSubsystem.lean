-- Prove2me | Theorems.hex_6b.hex_db.Thm_Scott1980_Neighborhood_Subsystem_isFinitary_retractionOfSubsystem
-- name    : Scott1980.Neighborhood.Subsystem.isFinitary_retractionOfSubsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:55:26.202731+00:00
-- url     : https://prove2.me/theorems/6bdb1375-eb17-5e02-8c08-64078d921246
-- title:
--   Subsystem: is Finitary retraction Of Subsystem
-- statement:
--   **Every `retractionOfSubsystem h` is finitary** (Definition 8.3): its fixed-point set is
--   isomorphic to `|D|` itself, by Proposition 8.2's `elementIso`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L70-L72
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L70-L72

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
variable {h : D ◁ E}

theorem Scott1980.Neighborhood.Subsystem.isFinitary_retractionOfSubsystem (h : D ◁ E) :
    IsFinitary (retractionOfSubsystem h) := by sorry
