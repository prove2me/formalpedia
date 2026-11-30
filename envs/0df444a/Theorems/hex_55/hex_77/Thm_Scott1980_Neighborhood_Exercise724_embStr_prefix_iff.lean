-- Prove2me | Theorems.hex_55.hex_77.Thm_Scott1980_Neighborhood_Exercise724_embStr_prefix_iff
-- name    : Scott1980.Neighborhood.Exercise724.embStr_prefix_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:23:56.640673+00:00
-- url     : https://prove2.me/theorems/55771f1b-5906-561e-9702-4a9a2ca955c5
-- title:
--   Exercise724: emb Str prefix iff
-- statement:
--   **`embStr` is an order-embedding of the prefix posets** (`Σ*`'s into `List ℕ`'s): it respects
--   and reflects the initial-segment relation, since `bitToNat` is injective.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L848-L858
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L848-L858

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.embStr_prefix_iff : ∀ σ τ : ExampleB.Str, embStr σ <+: embStr τ ↔ σ <+: τ := by sorry
