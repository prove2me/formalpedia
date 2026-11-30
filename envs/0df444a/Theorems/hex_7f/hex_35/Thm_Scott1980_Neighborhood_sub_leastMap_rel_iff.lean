-- Prove2me | Theorems.hex_7f.hex_35.Thm_Scott1980_Neighborhood_sub_leastMap_rel_iff
-- name    : Scott1980.Neighborhood.sub_leastMap_rel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:00.555676+00:00
-- url     : https://prove2.me/theorems/7f351a7a-6a9f-52d6-824a-fc5143e3943a
-- title:
--   Neighborhood: sub least Map rel iff
-- statement:
--   **`sub` of `Xenum n`'s least map, in fully decidable-existential form.** Combines
--   `sub_rel_iff_exists_index` with Theorem 7.6's `leastMap_Xenum_rel`/`Xenum_codePair` to turn the
--   witness condition `ĝₙ.rel (X_y) (X_y)` into the recursively decidable function-space inclusion
--   `Xenum n ⊆ Xenum (codePair y y)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L97-L104
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L97-L104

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

theorem Scott1980.Neighborhood.sub_leastMap_rel_iff (n a b : ℕ) :
    (sub (toApproxMap ((funSpace E E).principal (Xenum_mem P P gN hgN n)))).rel
        (P.X a) (P.X b) ↔
      ∃ y : ℕ, Xenum P P gN n ⊆ Xenum P P gN (codePair y y) ∧
        P.X a ⊆ P.X y ∧ P.X y ⊆ P.X b := by sorry
