-- Prove2me | Theorems.hex_79.hex_db.Thm_Scott1980_Neighborhood_exists_smash_witness
-- name    : Scott1980.Neighborhood.exists_smash_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:23:27.509935+00:00
-- url     : https://prove2.me/theorems/79db881f-5a74-56ec-beca-c82cade586fe
-- title:
--   Neighborhood: exists smash witness
-- statement:
--   **The compactness lemma.** If neither coordinate of `z` is `⊥`, some *proper* smash
--   neighbourhood witnesses `z.mem Y ⊆ Z` for any `Z ∈ z` — built from `exists_mem_ne_master_of_ne_bot`
--   witnesses on each coordinate, intersected against `Z`'s own decomposition via the *filter*
--   `inter_mem` of `z.fst`/`z.snd` (no `NeighborhoodSystem`-level consistency witness needed).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L254-L278
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L254-L278

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.exists_smash_witness {z : (prod D E).Element} (hx : z.fst ≠ D.bot) (hy : z.snd ≠ E.bot)
    {Z : Set (α ⊕ β)} (hzZ : z.mem Z) :
    ∃ Y, (Exercise510.smash D E).mem Y ∧ z.mem Y ∧ Y ⊆ Z := by sorry
