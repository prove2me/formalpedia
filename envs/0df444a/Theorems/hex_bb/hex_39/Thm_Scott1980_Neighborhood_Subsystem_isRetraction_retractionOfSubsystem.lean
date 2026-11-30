-- Prove2me | Theorems.hex_bb.hex_39.Thm_Scott1980_Neighborhood_Subsystem_isRetraction_retractionOfSubsystem
-- name    : Scott1980.Neighborhood.Subsystem.isRetraction_retractionOfSubsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:30.317312+00:00
-- url     : https://prove2.me/theorems/bb393ca4-62fb-4758-8890-5fbe0c95bba8
-- title:
--   Subsystem: is Retraction retraction Of Subsystem
-- statement:
--   **Proposition 8.2, first half.** `retractionOfSubsystem h` is a retraction: `a ∘ a = a`, via
--   `a ∘ a = i∘(j∘i)∘j = i∘I_D∘j = i∘j = a`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition82.lean#L64-L67
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition82.lean#L64-L67

import Definitions.hex_74.hex_79.Def_Scott1980_Neighborhood_Definition81
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem

theorem Scott1980.Neighborhood.Subsystem.isRetraction_retractionOfSubsystem (h : D ◁ E) :
    IsRetraction (retractionOfSubsystem h) := by sorry
