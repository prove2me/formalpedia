-- Prove2me | Theorems.hex_92.hex_0f.Thm_Scott1980_Neighborhood_Subsystem_retractionOfSubsystem_le_idMap
-- name    : Scott1980.Neighborhood.Subsystem.retractionOfSubsystem_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:52:55.850203+00:00
-- url     : https://prove2.me/theorems/920f1d0d-834d-51d0-8fb0-f80da61f8370
-- title:
--   Subsystem: retraction Of Subsystem le id Map
-- statement:
--   **Scott's remark before Definition 8.3.** Every retraction `a = retractionOfSubsystem h` of
--   Proposition 8.2 satisfies `a ⊑ I_E`: unwinding `X a Z ↔ ∃ Y ∈ D, X ⊆ Y ⊆ Z` gives `X ⊆ Z`
--   directly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L58-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L58-L61

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
variable {h : D ◁ E}

theorem Scott1980.Neighborhood.Subsystem.retractionOfSubsystem_le_idMap (h : D ◁ E) : retractionOfSubsystem h ≤ idMap E := by sorry
