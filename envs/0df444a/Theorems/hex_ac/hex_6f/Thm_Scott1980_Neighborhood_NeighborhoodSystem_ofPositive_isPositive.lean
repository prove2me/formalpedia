-- Prove2me | Theorems.hex_ac.hex_6f.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ofPositive_isPositive
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.ofPositive_isPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:40.09023+00:00
-- url     : https://prove2.me/theorems/ac6fe7e2-67ab-50ee-a651-ca9fc2990735
-- title:
--   Neighborhood System: of Positive is Positive
-- statement:
--   The system built by `ofPositive` is indeed positive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L132-L137
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L132-L137

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.NeighborhoodSystem.ofPositive_isPositive {α : Type*} (mem : Set α → Prop)
    (master : Set α) (master_nonempty : master.Nonempty) (master_mem : mem master)
    (sub_master : ∀ {X : Set α}, mem X → X ⊆ master)
    (pos : ∀ ⦃X Y : Set α⦄, mem X → mem Y → (mem (X ∩ Y) ↔ (X ∩ Y).Nonempty)) :
    (NeighborhoodSystem.ofPositive mem master master_nonempty master_mem sub_master pos).IsPositive := by sorry
