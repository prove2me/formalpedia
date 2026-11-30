-- Prove2me | Theorems.hex_75.hex_30.Thm_Scott1980_Neighborhood_sub_rel_iff_exists_index
-- name    : Scott1980.Neighborhood.sub_rel_iff_exists_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:29.898045+00:00
-- url     : https://prove2.me/theorems/7530ec1b-64b9-4c16-a7d1-7b04f099223d
-- title:
--   Neighborhood: sub rel iff exists index
-- statement:
--   **`sub`'s defining existential, reindexed to presentation indices.** `sub f` relates presented
--   neighbourhoods `X_a`, `X_b` iff some presented `X_y` witnesses Scott's formula (`P.surj` turns the
--   arbitrary witness neighbourhood `Y` of `sub_rel` into an index `y`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L82-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L82-L91

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}
variable (P : ComputablePresentation E) (gN : ℕ → ℕ)
  (hgN : ∀ c, gN c = 1 ↔
    (stepFun (funListOf P P (decodeList c)) : Set (ApproximableMap E E)).Nonempty)

theorem Scott1980.Neighborhood.sub_rel_iff_exists_index {f : ApproximableMap E E} {a b : ℕ} :
    (sub f).rel (P.X a) (P.X b) ↔
      ∃ y : ℕ, f.rel (P.X y) (P.X y) ∧ P.X a ⊆ P.X y ∧ P.X y ⊆ P.X b := by sorry
