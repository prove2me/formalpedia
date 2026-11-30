-- Prove2me | Theorems.hex_a2.hex_08.Thm_Scott1980_Neighborhood_consCharAt_spec
-- name    : Scott1980.Neighborhood.consCharAt_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:10:46.987253+00:00
-- url     : https://prove2.me/theorems/a2080020-83b6-4e2d-a9a1-0e2561f878c9
-- title:
--   Neighborhood: cons Char At spec
-- statement:
--   The Neighborhood construction uses the cons Char At spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L476-L490
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L476-L490

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.consCharAt_spec (projFn fc : ℕ → ℕ)
    (hfc : ∀ s, fc s = 1 ↔ ∃ k, P.X k ⊆ P.X s.unpair.1 ∩ P.X s.unpair.2) (w : ℕ) :
    consCharAt P projFn fc w = 1 ↔
      V.mem (interFrom P V.master
        (List.map projFn (bitSelect (decodeList w.unpair.2) w.unpair.1))) := by sorry
