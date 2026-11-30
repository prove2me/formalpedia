-- Prove2me | Theorems.hex_8b.hex_ee.Thm_Scott1980_Neighborhood_mem_toElementMap_retractionOfSubsystem_smash
-- name    : Scott1980.Neighborhood.mem_toElementMap_retractionOfSubsystem_smash
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:17:42.607311+00:00
-- url     : https://prove2.me/theorems/8bee5363-9fed-5f9f-98b4-7dd18e2d4b07
-- title:
--   Neighborhood: mem to Element Map retraction Of Subsystem smash
-- statement:
--   The closed form of `Subsystem.retractionOfSubsystem`'s elementwise action, specialized to
--   `smash_subsystem_prod`, simplified using that `z` is already up-closed: the existential witness
--   `X ⊆ Y ⊆ Z` of Proposition 8.2's formula collapses to `z.mem Y` directly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L236-L248
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L236-L248

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.mem_toElementMap_retractionOfSubsystem_smash {z : (prod D E).Element}
    {Z : Set (α ⊕ β)} :
    ((Subsystem.retractionOfSubsystem (smash_subsystem_prod (D := D) (E := E))).toElementMap z).mem
        Z ↔
      (prod D E).mem Z ∧ ∃ Y, (Exercise510.smash D E).mem Y ∧ z.mem Y ∧ Y ⊆ Z := by sorry
