-- Prove2me | Theorems.hex_ad.hex_9d.Thm_Scott1980_Neighborhood_Exercise514_tag_injective
-- name    : Scott1980.Neighborhood.Exercise514.tag_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:47:07.319939+00:00
-- url     : https://prove2.me/theorems/ad9d8f82-d323-5c08-ad8b-b46ffcbc3e07
-- title:
--   Exercise514: tag injective
-- statement:
--   **The tag is one-one**, jointly in both arguments (induction on the list + `num_injective`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L83-L113
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L83-L113

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.tag_injective : ∀ {ns₁ ns₂ : List ℕ} {m₁ m₂ : ℕ},
    tag ns₁ m₁ = tag ns₂ m₂ → ns₁ = ns₂ ∧ m₁ = m₂ := by sorry
